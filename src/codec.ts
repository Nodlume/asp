/**
 * Bidirectional codecs between TypeScript values and ASP `GroundTerm`s, plus
 * phantom-typed `Expr<T>` and wildcard primitives shared with the rule builders.
 */
import { CodecError, assertIdent, termToString } from './terms.js';
import type { GroundTerm, Term } from './types.js';

export { CodecError, assertIdent } from './terms.js';

/** Bidirectional mapping between a TypeScript domain type `T` and an ASP `GroundTerm`. */
export interface Codec<T> {
  readonly encode: (value: T) => GroundTerm;
  readonly decode: (term: GroundTerm) => T;
}

/** Extracts the TypeScript type carried by a `Codec` or `Expr`. */
export type Infer<C> = C extends Codec<infer T> ? T : C extends Expr<infer U> ? U : never;

/** Maps a tuple of codecs to the corresponding tuple of TypeScript value types. */
export type DecodedTuple<Cs extends readonly Codec<any>[]> = {
  -readonly [I in keyof Cs]: Infer<Cs[I]>;
};

declare const EXPR_TYPE: unique symbol;

/** A typed ASP term expression carrying compile-time sort `T` and its runtime `Codec`. */
export interface Expr<out T> {
  readonly kind: 'expr';
  readonly term: Term;
  readonly codec: Readonly<{ encode(value: any): GroundTerm; decode(term: GroundTerm): T }>;
  readonly [EXPR_TYPE]?: () => T;
}

/** Sentinel type for the anonymous wildcard `_`. Each occurrence mints a fresh variable. */
export interface Wildcard {
  readonly kind: 'wildcard';
}

/** Anonymous wildcard `_`. Each occurrence inside a predicate, tuple, or function call creates a distinct variable. */
export const _: Wildcard = Object.freeze({ kind: 'wildcard' as const });

/** An expression or raw TypeScript literal of sort `T` (excluding wildcards). */
export type TermInput<T> = Expr<T> | T;

/** An expression, raw TypeScript literal, or `_` wildcard accepted in predicate and compound-term argument slots. */
export type ArgInput<T> = Expr<T> | T | Wildcard;

/** Maps a tuple of TypeScript value types to their corresponding `ArgInput` parameter tuple. */
export type ArgInputs<Args extends readonly unknown[]> = {
  [I in keyof Args]: ArgInput<Args[I]>;
};

let anonCounter = 0;

const brandedExprs = new WeakSet<object>();

/** Register a genuine `Expr` or `Var` object in the runtime brand registry. */
export function brandExpr<E extends Expr<any>>(expr: E): E {
  brandedExprs.add(expr);
  return expr;
}

/** Allocate a fresh anonymous variable term (`_1`, `_2`, ...) with display label `_`. */
export function freshWildcardTerm(): Term {
  return { kind: 'var', name: `_${++anonCounter}`, label: '_' };
}

/** Type guard for genuine `Expr<T>` handles constructed by this package. */
export function isExpr<T = unknown>(value: unknown): value is Expr<T> {
  return typeof value === 'object' && value !== null && brandedExprs.has(value);
}

/** Type guard for the `_` wildcard token. */
export function isWildcard(value: unknown): value is Wildcard {
  return value === _;
}

/** Construct an `Expr<T>` wrapping an AST `Term` and its `Codec<T>`. */
export function makeExpr<T>(term: Term, codec: Codec<T>): Expr<T> {
  return brandExpr({ kind: 'expr', term, codec });
}

/** Convert an `ArgInput<T>` (expression, wildcard, or literal JS value) into an AST `Term`. */
export function resolveArg<T>(codec: Codec<T>, input: ArgInput<T>): Term {
  if (input === _) return freshWildcardTerm();
  if (isExpr<T>(input)) return input.term;
  return codec.encode(input as T);
}

/** Convert a `TermInput<T>` (expression or literal JS value, no wildcard) into an AST `Term`. */
export function resolveTerm<T>(codec: Codec<T>, input: TermInput<T>): Term {
  if (input === _) throw new CodecError('wildcard "_" is only allowed inside predicate, tuple, or function arguments');
  if (isExpr<T>(input)) return input.term;
  return codec.encode(input as T);
}

// ------------------------------------------------------------------ built-in codecs

function showBadTerm(term: unknown): string {
  try {
    return termToString(term as GroundTerm);
  } catch {
    return String(term);
  }
}

/** Safe 53-bit signed integer codec (`{ kind: 'num' }`). */
export const intCodec: Codec<number> = {
  encode(value: number): GroundTerm {
    if (typeof value !== 'number' || !Number.isSafeInteger(value)) {
      throw new CodecError(`expected safe integer, got ${String(value)}`);
    }
    return { kind: 'num', value: value === 0 ? 0 : value };
  },
  decode(term: GroundTerm): number {
    if (!term || term.kind !== 'num' || typeof term.value !== 'number' || !Number.isSafeInteger(term.value)) {
      throw new CodecError(`expected integer term, got ${showBadTerm(term)}`);
    }
    return term.value === 0 ? 0 : term.value;
  },
};

/** Quoted string codec (`{ kind: 'str' }`). */
export const strCodec: Codec<string> = {
  encode(value: string): GroundTerm {
    if (typeof value !== 'string') throw new CodecError(`expected string, got ${String(value)}`);
    return { kind: 'str', value };
  },
  decode(term: GroundTerm): string {
    if (!term || term.kind !== 'str' || typeof term.value !== 'string') {
      throw new CodecError(`expected string term, got ${showBadTerm(term)}`);
    }
    return term.value;
  },
};

/** Boolean codec encoded as the symbolic constants `true` and `false`. */
export const boolCodec: Codec<boolean> = {
  encode(value: boolean): GroundTerm {
    if (typeof value !== 'boolean') throw new CodecError(`expected boolean, got ${String(value)}`);
    return { kind: 'sym', name: value ? 'true' : 'false' };
  },
  decode(term: GroundTerm): boolean {
    if (term && term.kind === 'sym' && term.name === 'true') return true;
    if (term && term.kind === 'sym' && term.name === 'false') return false;
    throw new CodecError(`expected boolean symbol (true/false), got ${showBadTerm(term)}`);
  },
};

function validateGroundTerm(term: GroundTerm, active: Set<object> = new Set()): GroundTerm {
  if (!term || typeof term !== 'object') {
    throw new CodecError(`expected GroundTerm object, got ${String(term)}`);
  }
  switch (term.kind) {
    case 'num':
      if (typeof term.value !== 'number' || !Number.isSafeInteger(term.value)) {
        throw new CodecError(`expected safe integer GroundTerm, got ${String(term.value)}`);
      }
      return Object.is(term.value, -0) ? { kind: 'num', value: 0 } : term;
    case 'str':
      if (typeof term.value !== 'string') {
        throw new CodecError(`expected string GroundTerm, got ${String(term.value)}`);
      }
      return term;
    case 'sym':
      assertIdent(term.name, 'symbol', true);
      return term;
    case 'fn': {
      if (typeof term.name !== 'string' || !Array.isArray(term.args)) {
        throw new CodecError('expected function GroundTerm with string name and args array');
      }
      if (term.name !== '') assertIdent(term.name, 'function name', true);
      if (active.has(term)) throw new CodecError('cyclic GroundTerm is not allowed');
      active.add(term);
      let changed = false;
      const nextArgs: GroundTerm[] = [];
      for (let i = 0; i < term.args.length; i++) {
        if (!Object.hasOwn(term.args, i)) throw new CodecError('sparse GroundTerm args array is not allowed');
        const orig = term.args[i];
        const clean = validateGroundTerm(orig, active);
        if (clean !== orig) changed = true;
        nextArgs.push(clean);
      }
      active.delete(term);
      return changed ? { kind: 'fn', name: term.name, args: nextArgs } : term;
    }
    default:
      throw new CodecError(`invalid GroundTerm kind "${String((term as { kind?: unknown }).kind)}"`);
  }
}

/** Validated codec for raw `GroundTerm` values. */
export const termCodec: Codec<GroundTerm> = {
  encode(value: GroundTerm): GroundTerm {
    return validateGroundTerm(value);
  },
  decode(term: GroundTerm): GroundTerm {
    return validateGroundTerm(term);
  },
};

/** Finite symbolic enum codec returned by `t.sym('r', 'g', 'b')`, with `.values` and `.pool()`. */
export interface EnumSymCodec<S extends string> extends Codec<S> {
  readonly values: readonly S[];
  /** Expand all declared symbols (or the given subset) as a Clingo pool `(a;b;c)` expression. */
  pool(...subset: readonly S[]): Expr<S>;
}

function symCodec(): Codec<string>;
function symCodec<const S extends readonly [string, ...string[]]>(...allowed: S): EnumSymCodec<S[number]>;
function symCodec(...allowed: string[]): Codec<string> | EnumSymCodec<string> {
  if (allowed.length === 0) {
    return {
      encode(value: string): GroundTerm {
        if (typeof value !== 'string') throw new CodecError(`expected symbol string, got ${String(value)}`);
        assertIdent(value, 'symbol', true);
        return { kind: 'sym', name: value };
      },
      decode(term: GroundTerm): string {
        if (!term || term.kind !== 'sym') throw new CodecError(`expected symbol term, got ${showBadTerm(term)}`);
        assertIdent(term.name, 'symbol', true);
        return term.name;
      },
    };
  }
  for (const s of allowed) assertIdent(s, 'symbol', true);
  const values = Object.freeze([...new Set(allowed)]);
  const set = new Set<string>(values);
  const codec: EnumSymCodec<string> = {
    values,
    encode(value: string): GroundTerm {
      if (!set.has(value)) {
        throw new CodecError(`expected one of [${values.join(', ')}], got ${JSON.stringify(value)}`);
      }
      return { kind: 'sym', name: value };
    },
    decode(term: GroundTerm): string {
      if (term.kind !== 'sym' || !set.has(term.name)) {
        throw new CodecError(`expected symbol in [${values.join(', ')}], got ${termToString(term)}`);
      }
      return term.name;
    },
    pool(...subset: readonly string[]): Expr<string> {
      const items = subset.length === 0 ? values : subset;
      if (items.length === 0) throw new CodecError('pool requires at least one alternative');
      const terms = items.map((item) => codec.encode(item));
      return makeExpr(terms.length === 1 ? terms[0] : { kind: 'pool', terms }, codec);
    },
  };
  return codec;
}

/** Codec and typed term constructor for anonymous ASP tuples `(t1, t2, ...)`. */
export interface TupleCodec<Args extends readonly unknown[]> extends Codec<Args> {
  readonly codecs: { readonly [I in keyof Args]: Codec<Args[I]> };
  (...args: ArgInputs<Args>): Expr<Args>;
}

/** Codec and typed term constructor for named Herbrand function terms `f(t1, t2, ...)`. */
export interface FnCodec<Args extends readonly unknown[]> extends Codec<Args> {
  readonly name: string;
  readonly codecs: { readonly [I in keyof Args]: Codec<Args[I]> };
  (...args: ArgInputs<Args>): Expr<Args>;
}

function makeCompoundCodec<const Cs extends readonly Codec<any>[]>(
  name: string,
  codecs: Cs,
): TupleCodec<DecodedTuple<Cs>> | FnCodec<DecodedTuple<Cs>> {
  type Args = DecodedTuple<Cs>;
  const arity = codecs.length;
  const encode = (value: Args): GroundTerm => {
    if (!Array.isArray(value) || value.length !== arity) {
      throw new CodecError(`expected ${name || 'tuple'} of length ${arity}, got ${ JSON.stringify(value) }`);
    }
    return { kind: 'fn', name, args: codecs.map((c, i) => c.encode(value[i])) };
  };
  const decode = (term: GroundTerm): Args => {
    if (term.kind !== 'fn' || term.name !== name || term.args.length !== arity) {
      throw new CodecError(`expected ${name || 'tuple'}/${arity} term, got ${termToString(term)}`);
    }
    return codecs.map((c, i) => c.decode(term.args[i])) as Args;
  };
  const build = (...args: ArgInputs<Args>): Expr<Args> => {
    if (args.length !== arity) {
      throw new CodecError(`${name || 'tuple'} expects ${arity} argument${arity === 1 ? '' : 's'}, got ${args.length}`);
    }
    const termArgs = codecs.map((c, i) => resolveArg(c, args[i]));
    return makeExpr({ kind: 'fn', name, args: termArgs }, callable as unknown as Codec<Args>);
  };
  if (name !== '') Object.defineProperty(build, 'name', { value: name, configurable: true });
  const callable = Object.assign(build, {
    codecs,
    encode,
    decode,
  });
  return callable as unknown as TupleCodec<Args> | FnCodec<Args>;
}

/** Construct a codec (and expression builder) for ASP tuples `(a, b, ...)`. */
export function tupleCodec<const Cs extends readonly Codec<any>[]>(...codecs: Cs): TupleCodec<DecodedTuple<Cs>> {
  return makeCompoundCodec('', codecs) as TupleCodec<DecodedTuple<Cs>>;
}

/** Construct a codec (and expression builder) for Herbrand function terms `f(a, b, ...)`. */
export function fnCodec<const Cs extends readonly [Codec<any>, ...Codec<any>[]]>(
  name: string,
  ...codecs: Cs
): FnCodec<DecodedTuple<Cs>> {
  assertIdent(name, 'function name');
  return makeCompoundCodec(name, codecs) as FnCodec<DecodedTuple<Cs>>;
}

/** Built-in term codecs for declaring typed predicates, variables, tuples, and compound terms. */
export const t = Object.freeze({
  /** Safe integer (`num`). */
  int: intCodec,
  /** Quoted string (`str`). */
  str: strCodec,
  /** Boolean encoded as symbol `true` or `false`. */
  bool: boolCodec,
  /** Symbolic constant (`sym`), either open (`t.sym()`) or restricted to a finite union (`t.sym('r', 'g', 'b')`). */
  sym: symCodec,
  /** Tuple `(a, b, ...)` — acts as both a `Codec` and an `Expr` constructor. */
  tuple: tupleCodec,
  /** Compound function term `f(a, b, ...)` — acts as both a `Codec` and an `Expr` constructor. */
  fn: fnCodec,
  /** Raw `GroundTerm` passthrough. */
  term: termCodec,
});
