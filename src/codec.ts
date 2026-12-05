/**
 * Bidirectional codecs between TypeScript values and ASP `GroundTerm`s, plus
 * phantom-typed `Expr<T>` and wildcard primitives shared with the rule builders.
 */
import { termToString } from './terms.js';
import type { GroundTerm, Term } from './types.js';

/** Thrown when encoding an invalid JS value into a term or decoding an incompatible `GroundTerm`. */
export class CodecError extends TypeError {}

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

const IDENT_RE = /^[a-z][A-Za-z0-9_']*$/;
const NEG_IDENT_RE = /^-?[a-z][A-Za-z0-9_']*$/;

/** Validate a Clingo lowercase identifier (predicate, function, or symbol name). */
export function assertIdent(name: string, what: string, allowNeg = false): void {
  const ok = (allowNeg ? NEG_IDENT_RE : IDENT_RE).test(name) && name !== 'not' && name !== '-not';
  if (!ok) {
    throw new CodecError(
      `invalid ${what} "${name}": expected a lowercase identifier matching ${allowNeg ? '[-][a-z][A-Za-z0-9_\']*' : '[a-z][A-Za-z0-9_\']*'} (and not "not")`,
    );
  }
}

let anonCounter = 0;

/** Allocate a fresh anonymous variable term (`_1`, `_2`, ...) with display label `_`. */
export function freshWildcardTerm(): Term {
  return { kind: 'var', name: `_${++anonCounter}`, label: '_' };
}

/** Type guard for `Expr<T>`. */
export function isExpr<T = unknown>(value: unknown): value is Expr<T> {
  return typeof value === 'object' && value !== null && (value as { kind?: unknown }).kind === 'expr' && 'term' in value && 'codec' in value;
}

/** Type guard for the `_` wildcard token. */
export function isWildcard(value: unknown): value is Wildcard {
  return typeof value === 'object' && value !== null && (value as { kind?: unknown }).kind === 'wildcard';
}

/** Construct an `Expr<T>` wrapping an AST `Term` and its `Codec<T>`. */
export function makeExpr<T>(term: Term, codec: Codec<T>): Expr<T> {
  return { kind: 'expr', term, codec };
}

/** Convert an `ArgInput<T>` (expression, wildcard, or literal JS value) into an AST `Term`. */
export function resolveArg<T>(codec: Codec<T>, input: ArgInput<T>): Term {
  if (isWildcard(input)) return freshWildcardTerm();
  if (isExpr<T>(input)) return input.term;
  return codec.encode(input);
}

/** Convert a `TermInput<T>` (expression or literal JS value, no wildcard) into an AST `Term`. */
export function resolveTerm<T>(codec: Codec<T>, input: TermInput<T>): Term {
  if (isWildcard(input)) throw new CodecError('wildcard "_" is only allowed inside predicate, tuple, or function arguments');
  if (isExpr<T>(input)) return input.term;
  return codec.encode(input);
}

// ------------------------------------------------------------------ built-in codecs

/** Safe 53-bit signed integer codec (`{ kind: 'num' }`). */
export const intCodec: Codec<number> = {
  encode(value: number): GroundTerm {
    if (typeof value !== 'number' || !Number.isSafeInteger(value)) {
      throw new CodecError(`expected safe integer, got ${String(value)}`);
    }
    return { kind: 'num', value };
  },
  decode(term: GroundTerm): number {
    if (term.kind !== 'num') throw new CodecError(`expected integer term, got ${termToString(term)}`);
    return term.value;
  },
};

/** Quoted string codec (`{ kind: 'str' }`). */
export const strCodec: Codec<string> = {
  encode(value: string): GroundTerm {
    if (typeof value !== 'string') throw new CodecError(`expected string, got ${String(value)}`);
    return { kind: 'str', value };
  },
  decode(term: GroundTerm): string {
    if (term.kind !== 'str') throw new CodecError(`expected string term, got ${termToString(term)}`);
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
    if (term.kind === 'sym' && term.name === 'true') return true;
    if (term.kind === 'sym' && term.name === 'false') return false;
    throw new CodecError(`expected boolean symbol (true/false), got ${termToString(term)}`);
  },
};

/** Passthrough codec for raw `GroundTerm` values. */
export const termCodec: Codec<GroundTerm> = {
  encode(value: GroundTerm): GroundTerm {
    return value;
  },
  decode(term: GroundTerm): GroundTerm {
    return term;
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
        if (term.kind !== 'sym') throw new CodecError(`expected symbol term, got ${termToString(term)}`);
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
