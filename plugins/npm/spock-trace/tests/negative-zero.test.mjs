import assert from "node:assert/strict";
import { EventEmitter } from "node:events";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { PassThrough } from "node:stream";
import { describe, test } from "node:test";
import vm from "node:vm";
import { DstEmitter } from "../dist/esm/dst.js";
import {
  SpockConformanceError,
  createTrace,
  expectConforms,
  formatReportSummary,
  runDrive,
  toNdjson,
} from "../dist/esm/index.js";

describe("spock-trace negative zero serialization (Bug #4)", () => {
  test("toNdjson preserves -0 as -0.0 in state, nested containers, and args while keeping +0 as 0", () => {
    const trace = createTrace({
      neg: -0,
      pos: 0,
      nested: { a: -0, b: 0, arr: [-0, 0, -1.5, 2.25] },
      literal: "-0.0",
      escaped: 'quote"and\\slash\n',
    });
    trace.step("act", { x: -0 }, [-0, 0, { z: -0 }]);

    const lines = trace.toNdjson().trim().split("\n");
    assert.equal(lines.length, 2);
    assert.equal(
      lines[0],
      '{"state":{"neg":-0.0,"pos":0,"nested":{"a":-0.0,"b":0,"arr":[-0.0,0,-1.5,2.25]},"literal":"-0.0","escaped":"quote\\"and\\\\slash\\n"}}',
    );
    assert.equal(
      lines[1],
      '{"action":"act","args":[-0.0,0,{"z":-0.0}],"state":{"x":-0.0}}',
    );

    // Direct toNdjson call preserves -0 too.
    assert.equal(toNdjson([{ state: { x: -0, y: 0 } }]), '{"state":{"x":-0.0,"y":0}}\n');

    // Round-trip via JSON.parse recovers JS -0 vs +0.
    const parsed = JSON.parse(lines[0]);
    assert.equal(Object.is(parsed.state.neg, -0), true);
    assert.equal(Object.is(parsed.state.pos, 0), true);
    assert.equal(Object.is(parsed.state.nested.arr[0], -0), true);
    assert.equal(parsed.state.literal, "-0.0");
  });

  test("expectConforms matches JS -0 against -0.0 across f64/f32/f16/f8 and distinguishes -0 from +0", async () => {
    const dir = mkdtempSync(join(tmpdir(), "spock-trace-neg-zero-"));
    const specPath = join(dir, "signed_zero.spock");
    writeFileSync(
      specPath,
      [
        "struct State { a: f64, b: f32, c: f16, d: f8, n: Int }",
        "impl State {",
        "  action init() -> State { State { a: 0.0, b: 0.0f32, c: 0.0f16, d: 0.0f8, n: 0 } }",
        "  action to_neg(self) -> State { State { a: -0.0, b: -0.0f32, c: -0.0f16, d: -0.0f8, n: 0 } }",
        "  action to_pos(self) -> State { State { a: 0.0, b: 0.0f32, c: 0.0f16, d: 0.0f8, n: 1 } }",
        "  action next(self) -> State { any { self.to_neg(), self.to_pos() } }",
        "}",
        "model m { init = State::init; next = State::next; deadlock = false; }",
      ].join("\n"),
      "utf8",
    );

    try {
      // Exact match: -0 matches -0.0 for all four float widths while +0 matches Int 0.
      const report = await expectConforms(specPath, "m", { daemon: false }, (rec) => {
        rec.init({ a: 0, b: 0, c: 0, d: 0, n: 0 });
        rec.step("to_neg", { a: -0, b: -0, c: -0, d: -0, n: 0 });
        rec.step("to_pos", { a: 0, b: 0, c: 0, d: 0, n: 1 });
      });
      assert.equal(report.outcome.kind, "matches");
      assert.equal(report.matched, 3);

      // EventEmitter observer path preserves -0 through sanitizeState + toNdjson.
      const emitter = new EventEmitter();
      let recordedNdjson = "";
      const observed = await expectConforms(
        specPath,
        "m",
        { daemon: false, partial: true },
        (rec) => {
          rec.init({ a: 0, b: 0, c: 0, d: 0, n: 0 });
          rec.observeEmitter(emitter, ["to_neg"]);
          emitter.emit("to_neg", { a: -0, b: -0, c: -0, d: -0, n: 0 });
          recordedNdjson = rec.trace.toNdjson();
        },
      );
      const observedLines = recordedNdjson.trim().split("\n");
      assert.equal(observedLines.length, 2);
      assert.equal(
        observedLines[1],
        '{"action":"to_neg","state":{"a":-0.0,"b":-0.0,"c":-0.0,"d":-0.0,"n":0}}',
      );
      assert.equal(observed.outcome.kind, "matches");
      assert.equal(observed.matched, 2);

      // Integer boundary: JS -0 (e.g. `-4 % 2`) emits `-0.0`, which `spock trace`
      // rejects on `Int` fields with exit 150 unless normalized (e.g. `v + 0`).
      await assert.rejects(
        () =>
          expectConforms(specPath, "m", { daemon: false, partial: true }, (rec) => {
            rec.init({ a: 0, b: 0, c: 0, d: 0, n: -4 % 2 });
          }),
        (err) => {
          assert.ok(err instanceof SpockConformanceError);
          assert.equal(err.exitCode, 150);
          assert.equal(err.report.outcome.kind, "error");
          assert.match(err.message, /expected a value of Int, found -0\.0/);
          return true;
        },
      );

      // Divergence: observing -0 when spec expects +0.0 must fail with exit 14,
      // and the diagnostic summary must distinguish 0 from -0.0.
      await assert.rejects(
        () =>
          expectConforms(specPath, "m", { daemon: false, partial: true }, (rec) => {
            rec.init({ a: 0, b: 0, c: 0, d: 0, n: 0 });
            rec.step("to_pos", { a: -0, b: 0, c: 0, d: 0, n: 1 });
          }),
        (err) => {
          assert.ok(err instanceof SpockConformanceError);
          assert.equal(err.exitCode, 14);
          assert.equal(err.report.outcome.kind, "diverges");
          const summary = formatReportSummary(err.report);
          assert.match(summary, /a: spec expects 0, observed -0\.0/);
          return true;
        },
      );

      // Converse divergence: observing +0 when spec expects -0.0 reports -0.0 vs 0.
      await assert.rejects(
        () =>
          expectConforms(specPath, "m", { daemon: false, partial: true }, (rec) => {
            rec.init({ a: 0, b: 0, c: 0, d: 0, n: 0 });
            rec.step("to_neg", { a: 0, b: -0, c: -0, d: -0, n: 0 });
          }),
        (err) => {
          assert.ok(err instanceof SpockConformanceError);
          assert.equal(err.exitCode, 14);
          assert.equal(err.report.outcome.kind, "diverges");
          const summary = formatReportSummary(err.report);
          assert.match(summary, /a: spec expects -0\.0, observed 0/);
          return true;
        },
      );
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("DstEmitter preserves -0 as -0.0 in init, step, and step0", () => {
    const out = [];
    const emit = new DstEmitter((line) => out.push(line));
    emit.init({ x: -0, y: 0 });
    emit.step("State::move", [-0, 0], { x: -0, y: 0 });
    emit.step0("State::reset", { x: 0, y: -0 });

    assert.deepEqual(out, [
      '{"state":{"x":-0.0,"y":0}}',
      '{"action":"State::move","args":[-0.0,0],"state":{"x":-0.0,"y":0}}',
      '{"action":"State::reset","args":[],"state":{"x":0,"y":-0.0}}',
    ]);
  });

  test("runDrive preserves -0 as -0.0 in reset and step responses", async () => {
    const input = new PassThrough();
    const output = new PassThrough();
    const chunks = [];
    output.on("data", (chunk) => chunks.push(chunk));

    const loop = runDrive(
      {
        reset: () => ({ x: -0, y: 0 }),
        actions: {
          flip: () => ({ x: 0, y: -0 }),
        },
      },
      { input, output, exitOnQuit: false },
    );

    input.write('{"op":"reset","run":0,"seed":1}\n');
    input.write('{"op":"step","action":"State::flip","args":[]}\n');
    input.write('{"op":"quit"}\n');
    input.end();

    await loop;

    const lines = Buffer.concat(chunks).toString("utf8").trim().split("\n");
    assert.deepEqual(lines, [
      '{"state":{"x":-0.0,"y":0}}',
      '{"state":{"x":0,"y":-0.0}}',
    ]);
  });

  test("DstEmitter serializer matches JSON.stringify edge cases (mutating arrays, rawJSON, boxed primitives, toJSON)", () => {
    const emitOne = (state) => {
      const out = [];
      new DstEmitter((line) => out.push(line)).init(state);
      return out[0];
    };

    // Getter shrinking an array must emit valid JSON with nulls (not `[7,,]`).
    const shrinking = [1, 2, 3];
    Object.defineProperty(shrinking, "0", {
      enumerable: true,
      get() {
        shrinking.length = 1;
        return 7;
      },
    });
    assert.equal(emitOne({ x: shrinking }), '{"state":{"x":[7,null,null]}}');

    // Getter growing an array must only serialize the initial length.
    const growing = [1, 2];
    Object.defineProperty(growing, "0", {
      enumerable: true,
      get() {
        growing.push(99);
        return 5;
      },
    });
    assert.equal(emitOne({ x: growing }), '{"state":{"x":[5,2]}}');

    // JSON.rawJSON (Node 22+) emits the raw token directly, including when returned from toJSON.
    if (typeof JSON.rawJSON === "function") {
      assert.equal(
        emitOne({ x: JSON.rawJSON("9007199254740993") }),
        '{"state":{"x":9007199254740993}}',
      );
      assert.equal(
        emitOne({ x: { toJSON: () => JSON.rawJSON("123") } }),
        '{"state":{"x":123}}',
      );
    }

    // Cross-realm and overridden boxed primitives match ECMA-262 SerializeJSONProperty.
    assert.equal(emitOne({ x: vm.runInNewContext("new Number(7)") }), '{"state":{"x":7}}');
    assert.equal(emitOne({ x: vm.runInNewContext("new Number(-0)") }), '{"state":{"x":-0.0}}');
    assert.equal(emitOne({ x: vm.runInNewContext('new String("hi")') }), '{"state":{"x":"hi"}}');
    assert.equal(emitOne({ x: vm.runInNewContext("new Boolean(false)") }), '{"state":{"x":false}}');
    assert.equal(
      emitOne({ x: Object.assign(new Boolean(false), { valueOf: () => true }) }),
      '{"state":{"x":false}}',
    );
    assert.equal(
      emitOne({ x: Object.assign(new Number(1), { valueOf: () => 99 }) }),
      '{"state":{"x":99}}',
    );
    assert.equal(
      emitOne({ x: Object.assign(new String("a"), { toString: () => "b" }) }),
      '{"state":{"x":"b"}}',
    );
    assert.throws(() => emitOne({ x: Object(1n) }), TypeError);
    assert.throws(() => emitOne({ x: vm.runInNewContext("Object(1n)") }), TypeError);

    // Callable toJSON with shadowed `call` property still works via Reflect.apply.
    const shadowedToJson = Object.assign(() => "ok", { call: undefined });
    assert.equal(emitOne({ x: { toJSON: shadowedToJson } }), '{"state":{"x":"ok"}}');

    // BigInt.prototype.toJSON receives the actual property key (and does not recurse into JSON.stringify).
    const prevBigIntToJson = BigInt.prototype.toJSON;
    BigInt.prototype.toJSON = function (key) {
      return `${key}:${this.toString()}`;
    };
    try {
      assert.equal(emitOne({ x: 1n }), '{"state":{"x":"x:1"}}');
      assert.equal(emitOne({ x: Object(2n) }), '{"state":{"x":"x:2"}}');
    } finally {
      if (prevBigIntToJson === undefined) {
        delete BigInt.prototype.toJSON;
      } else {
        BigInt.prototype.toJSON = prevBigIntToJson;
      }
    }
  });
});
