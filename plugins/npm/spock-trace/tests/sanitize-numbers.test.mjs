import assert from "node:assert/strict";
import * as diagnosticsChannel from "node:diagnostics_channel";
import { EventEmitter } from "node:events";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { describe, test } from "node:test";
import { MessageChannel } from "node:worker_threads";
import {
  assertConforms,
  captureConsole,
  checkTrace,
  createOtelSpanProcessor,
  createRecorder,
  defaultRecordMapper,
  expectConforms,
  normalizeTraceInput,
  sanitizeState,
  sanitizeValue,
} from "../dist/esm/index.js";

const UNREPRESENTABLE_NUMBERS = [
  ["NaN", Number.NaN, /NaN/],
  ["Infinity", Number.POSITIVE_INFINITY, /Infinity/],
  ["-Infinity", Number.NEGATIVE_INFINITY, /-Infinity/],
  ["2^53", 2 ** 53, /safe integer/],
  ["-(2^53)", -(2 ** 53), /safe integer/],
  ["1e20", 1e20, /safe integer/],
  ["Number.MAX_VALUE", Number.MAX_VALUE, /safe integer/],
];

function createFloatSpec() {
  const dir = mkdtempSync(join(tmpdir(), "spock-trace-sanitize-num-"));
  const specPath = join(dir, "float_obs.spock");
  writeFileSync(
    specPath,
    [
      "struct State { x: f64 }",
      "impl State {",
      "  action init() -> State { State { x: 0.0 } }",
      "  action to_one(self) -> State { State { x: 1.0 } }",
      "  action next(self) -> State { self.to_one() }",
      "}",
      "model m { init = State::init; next = State::next; deadlock = false; }",
    ].join("\n"),
    "utf8",
  );
  return { dir, specPath };
}

describe("spock-trace numeric sanitization (Bug #3)", () => {
  test("sanitizeValue and sanitizeState reject non-finite numbers and unsafe integers with RangeError", () => {
    for (const [label, bad, pattern] of UNREPRESENTABLE_NUMBERS) {
      assert.throws(
        () => sanitizeValue(bad),
        (err) => err instanceof RangeError && pattern.test(err.message),
        `sanitizeValue(${label}) should throw RangeError`,
      );
      assert.throws(
        () => sanitizeState({ x: bad }),
        (err) => err instanceof RangeError && /state\.x/.test(err.message) && pattern.test(err.message),
        `sanitizeState({ x: ${label} }) should throw RangeError naming state.x`,
      );
    }

    // Non-finite error messages name the path and JSON.stringify behavior without
    // claiming that spock trace treats null as a wildcard.
    assert.throws(
      () => sanitizeState({ x: Number.NaN }),
      (err) => err instanceof RangeError && /state\.x/.test(err.message) && !/wildcard/i.test(err.message),
    );

    // Nested plain objects, arrays, Maps, and Sets also reject loudly instead of dropping.
    assert.throws(
      () => sanitizeState({ nested: { x: Number.NaN } }),
      (err) => err instanceof RangeError && /state\.nested\.x/.test(err.message),
    );
    assert.throws(
      () => sanitizeState({ items: [1, Number.POSITIVE_INFINITY] }),
      (err) => err instanceof RangeError && /state\.items\[1\]/.test(err.message),
    );
    assert.throws(
      () => sanitizeState(new Map([["x", 1e20]])),
      (err) => err instanceof RangeError && /state\.x/.test(err.message),
    );
    assert.throws(
      () => sanitizeState({ tags: new Set([1, Number.NaN]) }),
      (err) => err instanceof RangeError && /state\.tags\[1\]/.test(err.message),
    );

    // Skipped elements or sparse holes earlier in an Array or Set must not hide a
    // subsequent invalid number.
    assert.throws(
      () => sanitizeState({ x: [undefined, Number.NaN] }),
      (err) => err instanceof RangeError && /state\.x\[1\]/.test(err.message),
    );
    assert.throws(
      () => sanitizeState({ x: [Number.NaN, undefined] }),
      (err) => err instanceof RangeError && /state\.x\[0\]/.test(err.message),
    );
    // eslint-disable-next-line no-sparse-arrays
    assert.throws(
      () => sanitizeState({ x: [, Number.POSITIVE_INFINITY] }),
      (err) => err instanceof RangeError && /state\.x\[1\]/.test(err.message),
    );
    assert.throws(
      () => sanitizeState({ x: new Set([undefined, 1e20]) }),
      (err) => err instanceof RangeError && /state\.x\[1\]/.test(err.message),
    );

    // Caller-supplied seen Set must not retain stale entries after throwing RangeError.
    const seen = new Set();
    const nested = { bad: Number.NaN };
    assert.throws(() => sanitizeValue(nested, seen), RangeError);
    assert.equal(seen.size, 0);
  });

  test("sanitizeState keeps dropping non-JSON runtime objects and preserves valid finite numbers", () => {
    class FakeSocket {}
    const cyclic = { a: 1 };
    cyclic.self = cyclic;

    const clean = sanitizeState({
      zero: 0,
      negZero: -0,
      half: 0.5,
      maxSafe: Number.MAX_SAFE_INTEGER,
      minSafe: Number.MIN_SAFE_INTEGER,
      undef: undefined,
      fn: () => {},
      sym: Symbol("s"),
      buf: Buffer.from("abc"),
      arrBuf: new ArrayBuffer(4),
      badDate: new Date(Number.NaN),
      sock: new FakeSocket(),
      cyclic,
    });

    assert.equal(clean.zero, 0);
    assert.equal(Object.is(clean.negZero, -0), true);
    assert.equal(clean.half, 0.5);
    assert.equal(clean.maxSafe, Number.MAX_SAFE_INTEGER);
    assert.equal(clean.minSafe, Number.MIN_SAFE_INTEGER);
    assert.deepEqual(clean.cyclic, { a: 1 });
    assert.equal("undef" in clean, false);
    assert.equal("fn" in clean, false);
    assert.equal("sym" in clean, false);
    assert.equal("buf" in clean, false);
    assert.equal("arrBuf" in clean, false);
    assert.equal("badDate" in clean, false);
    assert.equal("sock" in clean, false);
  });

  test("observeEmitter rejects NaN, Infinity, and 1e20 under strict expectConforms instead of false-passing", async () => {
    const { dir, specPath } = createFloatSpec();
    try {
      for (const bad of [Number.NaN, Number.POSITIVE_INFINITY, 1e20]) {
        const emitter = new EventEmitter();
        await assert.rejects(
          () =>
            expectConforms(specPath, "m", { daemon: false }, (rec) => {
              rec.init({ x: 0 });
              rec.observeEmitter(emitter, ["to_one"]);
              emitter.emit("to_one", { x: bad });
            }),
          RangeError,
        );
        // Listener cleanup must still run when the emitter callback throws.
        assert.equal(emitter.listenerCount("to_one"), 0);
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("diagnostics_channel, logger, captureConsole, and otelSpanProcessor reject unrepresentable numbers while sparing unrelated logs and fields:false", async () => {
    // defaultRecordMapper: unrelated records with NaN/Infinity in args/arg are ignored.
    assert.equal(defaultRecordMapper({ msg: "metrics", arg: Number.NaN, args: [Infinity] }), null);

    // defaultRecordMapper: fields: false skips state sanitization.
    assert.deepEqual(
      defaultRecordMapper({ action: "to_one", state: { x: Number.NaN } }, { fields: false }),
      { action: "to_one", state: {} },
    );

    // defaultRecordMapper: Spock records with bad numbers reject loudly.
    assert.throws(() => defaultRecordMapper({ action: "to_one", x: Number.NaN }), RangeError);
    assert.throws(() => defaultRecordMapper({ action: "to_one", state: { x: 1e20 } }), RangeError);
    assert.throws(() => defaultRecordMapper({ action: "to_one", args: [Infinity] }), RangeError);

    // diagnostics_channel under strict expectConforms
    const { dir, specPath } = createFloatSpec();
    const channelName = `spock:sanitize-num:${Date.now()}:${Math.random()}`;
    const ch = diagnosticsChannel.channel(channelName);
    try {
      await assert.rejects(
        () =>
          expectConforms(specPath, "m", { daemon: false, channel: channelName }, () => {
            ch.publish({ event: "init", x: 0 });
            ch.publish({ action: "to_one", x: Number.NaN });
          }),
        RangeError,
      );
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }

    // logger + child bindings: bad state in child bindings throws on Spock emit,
    // while ignored metadata (such as nanosecond epoch `time`) is spared.
    const rec = createRecorder();
    const log = rec.logger({ bindings: { time: 1.75e18 } });
    log.info({ action: "to_one", x: 1 });
    assert.deepEqual(rec.trace.lines(), [{ action: "to_one", state: { x: 1 } }]);
    assert.throws(() => log.info({ x: 1e20 }, "to_one"), RangeError);
    const badChild = log.child({ x: Number.NaN });
    // Unrelated structured log does not throw; Spock log using the bound bad state throws RangeError.
    badChild.info({ msg: "unrelated structured log" });
    assert.throws(() => badChild.info({ action: "to_one" }), RangeError);
    // Overriding the bound bad field in a deeper child succeeds cleanly.
    badChild.child({ x: 1 }).info({ action: "to_one" });
    assert.deepEqual(rec.trace.lines(), [
      { action: "to_one", state: { x: 1 } },
      { action: "to_one", state: { x: 1 } },
    ]);
    rec.close();

    // captureConsole
    const cap = captureConsole();
    try {
      assert.throws(() => console.log({ action: "to_one", x: Number.NEGATIVE_INFINITY }), RangeError);
    } finally {
      cap.restore();
    }

    // otelSpanProcessor: onEnd never throws synchronously into the OTel SDK pipeline,
    // and surfaces captured numeric errors when reading or checking the trace/recorder.
    const proc = createOtelSpanProcessor();
    // Unrelated span without spock.* or state.* does not throw or record an error.
    proc.onEnd({ name: "http.get", attributes: { args: [Number.NaN] } });
    assert.equal(proc.trace.length, 0);
    assert.deepEqual(proc.trace.lines(), []);
    // Spock state attribute with bad number returns normally from onEnd, then fails reads.
    assert.doesNotThrow(() => proc.onEnd({ name: "to_one", attributes: { "state.x": 1e20 } }));
    assert.throws(() => proc.trace.lines(), RangeError);
    assert.throws(() => proc.trace.toNdjson(), RangeError);

    const proc2 = createOtelSpanProcessor();
    assert.doesNotThrow(() => proc2.onEnd({ name: "to_one", attributes: { "spock.state.x": Number.NaN } }));
    assert.throws(() => proc2.trace.lines(), RangeError);

    // Recorder-backed OTel processor rejects checkTrace even after prior valid spans.
    const otelSpec = createFloatSpec();
    try {
      const otelRec = createRecorder();
      const recProc = otelRec.otelSpanProcessor();
      recProc.onEnd({ name: "init", attributes: { "spock.init": true, "state.x": 0 } });
      recProc.onEnd({ name: "to_one", attributes: { "state.x": 1 } });
      assert.doesNotThrow(() =>
        recProc.onEnd({ name: "to_one", attributes: { "state.x": Number.NaN } }),
      );
      await assert.rejects(
        () => checkTrace(otelRec, otelSpec.specPath, { model: "m", daemon: false }),
        RangeError,
      );
      assert.throws(() => recProc.trace.toNdjson(), RangeError);
      otelRec.close();
    } finally {
      rmSync(otelSpec.dir, { recursive: true, force: true });
    }

    // otelSpanProcessor with fields: false ignores state.* values cleanly.
    const actionOnlyProc = createOtelSpanProcessor({ fields: false });
    actionOnlyProc.onEnd({ name: "to_one", attributes: { "state.x": Number.NaN } });
    assert.deepEqual(actionOnlyProc.trace.lines(), [{ action: "to_one", state: {} }]);
  });

  test("top-level checkTrace/assertConforms/normalizeTraceInput surface diagnostics_channel and EventTarget errors", async () => {
    const { dir, specPath } = createFloatSpec();
    const channelName = `spock:sanitize-top:${Date.now()}:${Math.random()}`;
    const ch = diagnosticsChannel.channel(channelName);
    try {
      const rec = createRecorder({ channel: channelName });
      ch.publish({ event: "init", x: 0 });
      ch.publish({ action: "to_one", x: 1 });
      ch.publish({ action: "to_one", x: Number.NaN });
      rec.close();

      assert.throws(() => normalizeTraceInput(rec), RangeError);
      assert.throws(() => rec.trace.toNdjson(), RangeError);
      assert.throws(() => rec.trace.lines(), RangeError);
      await assert.rejects(
        () => checkTrace(rec, specPath, { model: "m", daemon: false }),
        RangeError,
      );
      await assert.rejects(
        () => assertConforms(rec, specPath, { model: "m", daemon: false }),
        RangeError,
      );

      // EventTarget traps listener exceptions asynchronously; observeEmitter captures them.
      const target = new EventTarget();
      await assert.rejects(
        () =>
          expectConforms(specPath, "m", { daemon: false }, (r) => {
            r.init({ x: 0 });
            r.observeEmitter(target, ["to_one"]);
            target.dispatchEvent(Object.assign(new Event("to_one"), { x: Number.NaN }));
          }),
        RangeError,
      );

      // Node MessagePort exposes both on/off and addEventListener; observeEmitter must
      // guard its listener so bad numbers reject trace reads rather than leaking uncaughtException.
      const { port1, port2 } = new MessageChannel();
      const portRec = createRecorder({ init: { x: 0 } });
      try {
        portRec.observeEmitter(port1, {
          message: (msg) => ({ action: "to_one", state: sanitizeState(msg) }),
        });
        port2.postMessage({ x: 1 });
        port2.postMessage({ x: Number.NaN });
        await new Promise((resolve) => setTimeout(resolve, 25));
        assert.throws(() => portRec.trace.lines(), RangeError);
        await assert.rejects(
          () => checkTrace(portRec, specPath, { model: "m", daemon: false }),
          RangeError,
        );
      } finally {
        portRec.close();
        port1.close();
        port2.close();
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("logger bindings snapshot immutably and spare ignored metadata in both full and action-only modes", () => {
    const boundArgs = [3];
    const rec = createRecorder({ fields: false });
    const log = rec.logger({ bindings: { args: boundArgs, ignoredBadState: Number.NaN } });
    // Mutating boundArgs after logger creation must not change recorded action args.
    boundArgs[0] = 4;
    log.info({ action: "reserve" });
    const childArgs = [9];
    const child = log.child({ action: "release", args: childArgs });
    childArgs[0] = 10;
    child.info({ msg: "done" });
    assert.deepEqual(rec.trace.lines(), [
      { action: "reserve", args: [3], state: {} },
      { action: "release", args: [9], state: {} },
    ]);
    rec.close();

    // Custom mapper receives raw bindings including ignored high-precision metadata.
    const recCustom = createRecorder();
    const customLog = recCustom.logger({
      bindings: { time: 1.75e18 },
      mapper: (m) => ({ action: `${String(m.component)}_${String(m.op)}`, state: { ok: 1 } }),
    });
    customLog.child({ component: "auth" }).info({ op: "login" });
    assert.deepEqual(recCustom.trace.lines(), [{ action: "auth_login", state: { ok: 1 } }]);
    recCustom.close();
  });
});
