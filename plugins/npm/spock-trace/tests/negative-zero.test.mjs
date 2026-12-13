import assert from "node:assert/strict";
import { EventEmitter } from "node:events";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { PassThrough } from "node:stream";
import { describe, test } from "node:test";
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
      const observed = await expectConforms(
        specPath,
        "m",
        { daemon: false, partial: true },
        (rec) => {
          rec.init({ a: 0, b: 0, c: 0, d: 0, n: 0 });
          rec.observeEmitter(emitter, ["to_neg"]);
          emitter.emit("to_neg", { a: -0, b: -0, c: -0, d: -0, n: 0 });
        },
      );
      assert.equal(observed.outcome.kind, "matches");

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
});
