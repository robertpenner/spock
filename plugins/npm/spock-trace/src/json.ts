/**
 * JSON serializer matching `JSON.stringify` semantics on Node >= 18 and WASI runtimes
 * while preserving JavaScript negative zero (`-0`) as `-0.0` instead of `0`.
 *
 * `spock trace` distinguishes `-0.0` from `+0.0` across IEEE-754 float types (`f64`,
 * `f32`, `f16`, `f8`) via `serde_json` (`-0.0` parses as negative zero; `0` parses as
 * positive zero / integer zero). Standard `JSON.stringify(-0)` always emits `"0"`.
 */
function serializeJson(value: unknown, key: string, seen: Set<object>): string | undefined {
  if (value !== null && (typeof value === "object" || typeof value === "function")) {
    const toJSON = (value as { toJSON?: unknown }).toJSON;
    if (typeof toJSON === "function") {
      value = toJSON.call(value, key);
    }
  }

  if (value instanceof Number) {
    value = value.valueOf();
  } else if (value instanceof String) {
    value = value.valueOf();
  } else if (value instanceof Boolean) {
    value = value.valueOf();
  }

  if (value === null) return "null";
  if (typeof value === "boolean") return value ? "true" : "false";
  if (typeof value === "string") return JSON.stringify(value);
  if (typeof value === "number") {
    if (Object.is(value, -0)) return "-0.0";
    return JSON.stringify(value);
  }
  if (typeof value === "bigint") {
    return JSON.stringify(value);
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
      const parts: string[] = new Array(obj.length);
      for (let i = 0; i < obj.length; i += 1) {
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
