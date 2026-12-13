/**
 * JSON serializer matching `JSON.stringify` semantics on Node >= 18 and WASI runtimes
 * while preserving JavaScript negative zero (`-0`) as `-0.0` instead of `0`.
 *
 * `spock trace` distinguishes `-0.0` from `+0.0` across IEEE-754 float types (`f64`,
 * `f32`, `f16`, `f8`) via `serde_json` (`-0.0` parses as negative zero; `0` parses as
 * positive zero / integer zero). Standard `JSON.stringify(-0)` always emits `"0"`.
 *
 * Because JavaScript has a single `number` type and `spock-trace` serializes
 * schema-blind NDJSON, JS `-0` always emits `-0.0` (a float token). Callers observing
 * integer (`Int`, `Nat`, or range) fields from expressions that can yield `-0` (such
 * as `-4 % 2`) should normalize to `+0` (for example `value + 0`).
 */
const numberValueOf = Number.prototype.valueOf;
const stringValueOf = String.prototype.valueOf;
const booleanValueOf = Boolean.prototype.valueOf;
const bigIntValueOf = BigInt.prototype.valueOf;

const jsonWithRaw = JSON as typeof JSON & {
  isRawJSON?: (value: unknown) => boolean;
};

function unboxPrimitive(value: object): unknown {
  let isNumber = false;
  try {
    numberValueOf.call(value);
    isNumber = true;
  } catch {
    // not a boxed Number
  }
  if (isNumber) return Number(value);

  let isString = false;
  try {
    stringValueOf.call(value);
    isString = true;
  } catch {
    // not a boxed String
  }
  if (isString) return String(value);

  try {
    return booleanValueOf.call(value);
  } catch {
    // not a boxed Boolean
  }

  try {
    return bigIntValueOf.call(value);
  } catch {
    // not a boxed BigInt
  }

  return value;
}

function serializeJson(value: unknown, key: string, seen: Set<object>): string | undefined {
  if (
    value !== null &&
    (typeof value === "object" || typeof value === "function" || typeof value === "bigint")
  ) {
    const toJSON = (value as { toJSON?: unknown }).toJSON;
    if (typeof toJSON === "function") {
      value = Reflect.apply(toJSON, value, [key]);
    }
  }

  if (typeof jsonWithRaw.isRawJSON === "function" && jsonWithRaw.isRawJSON(value)) {
    return (value as { rawJSON: string }).rawJSON;
  }

  if (typeof value === "object" && value !== null && !Array.isArray(value)) {
    const proto = Object.getPrototypeOf(value);
    if (proto !== Object.prototype && proto !== null) {
      value = unboxPrimitive(value);
    }
  }

  if (value === null) return "null";
  if (typeof value === "boolean") return value ? "true" : "false";
  if (typeof value === "string") return JSON.stringify(value);
  if (typeof value === "number") {
    if (Object.is(value, -0)) return "-0.0";
    return JSON.stringify(value);
  }
  if (typeof value === "bigint") {
    throw new TypeError("Do not know how to serialize a BigInt");
  }
  if (value === undefined || typeof value === "function" || typeof value === "symbol") {
    return undefined;
  }

  const obj = value as object;
  if (seen.has(obj)) {
    throw new TypeError("Converting circular structure to JSON");
  }
  seen.add(obj);
  try {
    if (Array.isArray(obj)) {
      const len = obj.length;
      const parts: string[] = new Array(len);
      for (let i = 0; i < len; i += 1) {
        const serialized = serializeJson(obj[i], String(i), seen);
        parts[i] = serialized ?? "null";
      }
      return `[${parts.join(",")}]`;
    }

    const record = obj as Record<string, unknown>;
    const parts: string[] = [];
    for (const propKey of Object.keys(record)) {
      const serialized = serializeJson(record[propKey], propKey, seen);
      if (serialized !== undefined) {
        parts.push(`${JSON.stringify(propKey)}:${serialized}`);
      }
    }
    return `{${parts.join(",")}}`;
  } finally {
    seen.delete(obj);
  }
}

/** @internal */
export function stringifyTraceJson(value: unknown): string {
  const out = serializeJson(value, "", new Set());
  return out === undefined ? "undefined" : out;
}
