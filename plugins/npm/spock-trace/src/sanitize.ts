import type { TraceState } from "./types.js";

/** Sentinel returned when a runtime value cannot be represented as clean Spock JSON. */
export const SKIP: unique symbol = Symbol("spock.skip");

export function isPlainObject(value: unknown): value is Record<string, unknown> {
  if (typeof value !== "object" || value === null || Array.isArray(value)) return false;
  const proto = Object.getPrototypeOf(value);
  return proto === Object.prototype || proto === null;
}

/**
 * Convert an arbitrary JS runtime value into a safe Spock JSON value, or {@link SKIP}
 * if it is a non-JSON runtime object (functions, symbols, undefined, Buffers/TypedArrays,
 * circular references, or framework class instances such as Sockets, Requests, or Docs).
 *
 * Non-finite numbers (`NaN`, `Infinity`, `-Infinity`) and unsafe integers (`|x| >= 2^53`)
 * throw {@link RangeError} instead of returning {@link SKIP}, matching `createTrace` so
 * numeric failures cannot be silently dropped into `Seen::Unknown` wildcards.
 */
/** @internal */
export function sanitizeValueAt(value: unknown, seen: Set<object>, path: string): unknown {
  if (value === null || typeof value === "boolean" || typeof value === "string") {
    return value;
  }
  if (typeof value === "number") {
    if (!Number.isFinite(value)) {
      throw new RangeError(
        `spock-trace: ${path} is ${String(value)} (non-finite numbers cannot be represented in JSON; JSON.stringify encodes them as null)`,
      );
    }
    if (Number.isInteger(value) && !Number.isSafeInteger(value)) {
      throw new RangeError(
        `spock-trace: ${path} is not a safe integer (${String(value)})`,
      );
    }
    return value;
  }
  if (typeof value === "bigint") {
    const asNum = Number(value);
    return Number.isSafeInteger(asNum) ? asNum : value.toString();
  }
  if (
    value === undefined ||
    typeof value === "function" ||
    typeof value === "symbol"
  ) {
    return SKIP;
  }
  if (typeof value !== "object") {
    return SKIP;
  }
  if (seen.has(value)) {
    return SKIP;
  }

  // Binary buffers / typed arrays are runtime transport payloads, not spec values.
  if (ArrayBuffer.isView(value) || value instanceof ArrayBuffer) {
    return SKIP;
  }
  if (value instanceof Date) {
    return Number.isNaN(value.getTime()) ? SKIP : value.toISOString();
  }
  if (value instanceof URL) {
    return value.toString();
  }
  if (value instanceof Error) {
    return { name: value.name, message: value.message };
  }
  if (value instanceof Set) {
    seen.add(value);
    try {
      let hasSkipped = false;
      const out: unknown[] = [];
      let index = 0;
      for (const item of value) {
        const clean = sanitizeValueAt(item, seen, `${path}[${index}]`);
        if (clean === SKIP) {
          hasSkipped = true;
        } else if (!hasSkipped) {
          out.push(clean);
        }
        index += 1;
      }
      return hasSkipped ? SKIP : out;
    } finally {
      seen.delete(value);
    }
  }
  if (value instanceof Map) {
    seen.add(value);
    try {
      const out: Record<string, unknown> = {};
      for (const [k, v] of value.entries()) {
        const key = String(k);
        const clean = sanitizeValueAt(v, seen, `${path}.${key}`);
        if (clean !== SKIP) {
          out[key] = clean;
        }
      }
      return out;
    } finally {
      seen.delete(value);
    }
  }
  if (Array.isArray(value)) {
    seen.add(value);
    try {
      let hasSkipped = false;
      const out: unknown[] = [];
      for (let i = 0; i < value.length; i += 1) {
        if (!(i in value)) {
          hasSkipped = true;
          continue;
        }
        const clean = sanitizeValueAt(value[i], seen, `${path}[${i}]`);
        if (clean === SKIP) {
          hasSkipped = true;
        } else if (!hasSkipped) {
          out.push(clean);
        }
      }
      return hasSkipped ? SKIP : out;
    } finally {
      seen.delete(value);
    }
  }

  // Drop non-plain runtime class instances (Sockets, Requests, Docs, Streams, etc.)
  if (!isPlainObject(value)) {
    return SKIP;
  }

  seen.add(value);
  try {
    const out: Record<string, unknown> = {};
    for (const key of Object.keys(value)) {
      const clean = sanitizeValueAt(value[key], seen, `${path}.${key}`);
      if (clean !== SKIP) {
        out[key] = clean;
      }
    }
    return out;
  } finally {
    seen.delete(value);
  }
}

export function sanitizeValue(value: unknown, seen: Set<object> = new Set()): unknown {
  return sanitizeValueAt(value, seen, "value");
}

/**
 * Sanitize an object into a clean plain {@link TraceState}, dropping non-JSON runtime values
 * (undefined, functions, Buffers, circular references, and nested class instances) while
 * throwing {@link RangeError} on non-finite numbers (`NaN`, `+/-Infinity`) and unsafe integers.
 */
export function sanitizeState(value: unknown): TraceState {
  if (typeof value !== "object" || value === null || Array.isArray(value)) {
    return {};
  }
  if (value instanceof Map) {
    const clean = sanitizeValueAt(value, new Set(), "state");
    return isPlainObject(clean) ? clean : {};
  }
  const seen = new Set<object>([value]);
  const out: Record<string, unknown> = {};
  for (const key of Object.keys(value as Record<string, unknown>)) {
    const clean = sanitizeValueAt((value as Record<string, unknown>)[key], seen, `state.${key}`);
    if (clean !== SKIP) {
      out[key] = clean;
    }
  }
  return out;
}
