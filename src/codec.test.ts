import { describe, expect, it } from 'vitest';
import {
  CodecError,
  _,
  assertIdent,
  boolCodec,
  fnCodec,
  intCodec,
  isExpr,
  isWildcard,
  makeExpr,
  resolveArg,
  resolveTerm,
  strCodec,
  t,
  tupleCodec,
} from './codec.js';
import type { GroundTerm } from './types.js';

describe('assertIdent', () => {
  it('accepts lowercase identifiers and rejects invalid ones', () => {
    expect(() => assertIdent('edge_1', 'predicate')).not.toThrow();
    expect(() => assertIdent("a'b", 'predicate')).not.toThrow();
    for (const bad of ['Edge', '1a', '', 'a-b', 'not']) {
      expect(() => assertIdent(bad, 'predicate')).toThrow(CodecError);
    }
  });

  it('allows a leading minus only when allowNeg is set', () => {
    expect(() => assertIdent('-p', 'symbol')).toThrow(CodecError);
    expect(() => assertIdent('-p', 'symbol', true)).not.toThrow();
    expect(() => assertIdent('-not', 'symbol', true)).toThrow(CodecError);
  });

  it('mentions the kind and offending name in the message', () => {
    expect(() => assertIdent('Bad', 'function name')).toThrow(/invalid function name "Bad"/);
  });
});

describe('primitive codecs', () => {
  it('round-trips ints, strings and booleans', () => {
    expect(intCodec.encode(-5)).toEqual({ kind: 'num', value: -5 });
    expect(intCodec.decode({ kind: 'num', value: 7 })).toBe(7);
    expect(strCodec.encode('hi')).toEqual({ kind: 'str', value: 'hi' });
    expect(strCodec.decode({ kind: 'str', value: 'hi' })).toBe('hi');
    expect(boolCodec.encode(true)).toEqual({ kind: 'sym', name: 'true' });
    expect(boolCodec.decode({ kind: 'sym', name: 'false' })).toBe(false);
  });

  it('rejects non-safe-integers on encode', () => {
    expect(() => intCodec.encode(1.5)).toThrow(CodecError);
    expect(() => intCodec.encode(Number.MAX_SAFE_INTEGER + 1)).toThrow(/expected safe integer/);
    expect(() => intCodec.encode('1' as unknown as number)).toThrow(CodecError);
  });

  it('rejects wrong-kind terms on decode', () => {
    expect(() => intCodec.decode({ kind: 'str', value: 'x' })).toThrow(CodecError);
    expect(() => strCodec.decode({ kind: 'num', value: 1 })).toThrow(CodecError);
    expect(() => boolCodec.decode({ kind: 'sym', name: 'maybe' })).toThrow(/true\/false/);
    expect(() => strCodec.encode(3 as unknown as string)).toThrow(CodecError);
    expect(() => boolCodec.encode(1 as unknown as boolean)).toThrow(CodecError);
  });

  it('passes raw terms through t.term', () => {
    const term: GroundTerm = { kind: 'num', value: 3 };
    expect(t.term.encode(term)).toBe(term);
    expect(t.term.decode(term)).toBe(term);
  });
});

describe('t.sym', () => {
  it('open symbol codec validates identifiers', () => {
    const sym = t.sym();
    expect(sym.encode('red')).toEqual({ kind: 'sym', name: 'red' });
    expect(sym.encode('-red')).toEqual({ kind: 'sym', name: '-red' });
    expect(() => sym.encode('Red')).toThrow(CodecError);
    expect(() => sym.decode({ kind: 'num', value: 1 })).toThrow(CodecError);
  });

  it('enum codec restricts values and exposes deduplicated .values', () => {
    const color = t.sym('r', 'g', 'b', 'r');
    expect(color.values).toEqual(['r', 'g', 'b']);
    expect(color.decode({ kind: 'sym', name: 'g' })).toBe('g');
    expect(() => color.encode('x' as 'r')).toThrow(/expected one of \[r, g, b\]/);
    expect(() => color.decode({ kind: 'sym', name: 'x' })).toThrow(CodecError);
  });

  it('rejects invalid enum member names at construction', () => {
    expect(() => t.sym('ok', 'Bad')).toThrow(CodecError);
  });

  it('pool() expands all values, a subset, or collapses a single item', () => {
    const color = t.sym('r', 'g', 'b');
    const all = color.pool();
    expect(isExpr(all)).toBe(true);
    expect(all.term).toEqual({
      kind: 'pool',
      terms: [
        { kind: 'sym', name: 'r' },
        { kind: 'sym', name: 'g' },
        { kind: 'sym', name: 'b' },
      ],
    });
    expect(color.pool('g', 'b').term).toMatchObject({ kind: 'pool', terms: [{ name: 'g' }, { name: 'b' }] });
    expect(color.pool('b').term).toEqual({ kind: 'sym', name: 'b' });
    expect(() => color.pool('z' as 'r')).toThrow(CodecError);
  });
});

describe('tuple and function codecs', () => {
  it('tuple encodes/decodes anonymous fn terms', () => {
    const pair = tupleCodec(intCodec, strCodec);
    const term = pair.encode([1, 'a']);
    expect(term).toEqual({
      kind: 'fn',
      name: '',
      args: [
        { kind: 'num', value: 1 },
        { kind: 'str', value: 'a' },
      ],
    });
    expect(pair.decode(term)).toEqual([1, 'a']);
  });

  it('tuple encode and decode check arity', () => {
    const pair = t.tuple(intCodec, intCodec);
    expect(() => pair.encode([1] as unknown as [number, number])).toThrow(/tuple of length 2/);
    expect(() => pair.decode({ kind: 'fn', name: '', args: [{ kind: 'num', value: 1 }] })).toThrow(CodecError);
    expect(() => pair.decode({ kind: 'fn', name: 'f', args: [] })).toThrow(CodecError);
  });

  it('fn codec validates the name and matches it on decode', () => {
    expect(() => fnCodec('Bad', intCodec)).toThrow(CodecError);
    const pos = fnCodec('pos', intCodec, intCodec);
    expect(pos.name).toBe('pos');
    expect(pos.decode(pos.encode([2, 3]))).toEqual([2, 3]);
    expect(() => pos.decode({ kind: 'fn', name: 'other', args: [{ kind: 'num', value: 1 }, { kind: 'num', value: 2 }] })).toThrow(
      /expected pos\/2/,
    );
  });

  it('calling a compound codec builds an Expr from literals, exprs and wildcards', () => {
    const pos = t.fn('pos', intCodec, intCodec);
    const inner = makeExpr({ kind: 'var', name: 'X' }, intCodec);
    const e = pos(inner, 4);
    expect(isExpr(e)).toBe(true);
    expect(e.term).toEqual({
      kind: 'fn',
      name: 'pos',
      args: [{ kind: 'var', name: 'X' }, { kind: 'num', value: 4 }],
    });
    expect(e.codec).toBe(pos);
  });

  it('each wildcard argument mints a distinct variable', () => {
    const pair = t.tuple(intCodec, intCodec);
    const e = pair(_, _);
    expect(e.term.kind).toBe('fn');
    if (e.term.kind !== 'fn') throw new Error('unreachable');
    const [a, b] = e.term.args;
    expect(a).toMatchObject({ kind: 'var', label: '_' });
    expect(b).toMatchObject({ kind: 'var', label: '_' });
    expect((a as { name: string }).name).not.toBe((b as { name: string }).name);
  });

  it('rejects the wrong number of builder arguments', () => {
    const pair = t.tuple(intCodec, intCodec);
    expect(() => (pair as unknown as (...a: unknown[]) => unknown)(1)).toThrow(/tuple expects 2 arguments, got 1/);
    const one = t.fn('f', intCodec);
    expect(() => (one as unknown as (...a: unknown[]) => unknown)()).toThrow(/f expects 1 argument, got 0/);
  });

  it('propagates element encode errors', () => {
    const pair = t.tuple(intCodec, strCodec);
    expect(() => pair.encode([1.5, 'x'])).toThrow(CodecError);
  });
});

describe('guards and resolvers', () => {
  it('isExpr / isWildcard discriminate values', () => {
    const e = makeExpr({ kind: 'num', value: 1 }, intCodec);
    expect(isExpr(e)).toBe(true);
    expect(isExpr({ kind: 'expr' })).toBe(false);
    expect(isExpr(null)).toBe(false);
    expect(isExpr(5)).toBe(false);
    expect(isWildcard(_)).toBe(true);
    expect(isWildcard({ kind: 'wildcard' })).toBe(false);
    expect(isWildcard(e)).toBe(false);
    expect(isWildcard(undefined)).toBe(false);
  });

  it('resolveArg handles literals, exprs and wildcards', () => {
    const e = makeExpr({ kind: 'var', name: 'N' }, intCodec);
    expect(resolveArg(intCodec, 9)).toEqual({ kind: 'num', value: 9 });
    expect(resolveArg(intCodec, e)).toBe(e.term);
    expect(resolveArg(intCodec, _)).toMatchObject({ kind: 'var', label: '_' });
  });

  it('resolveTerm rejects wildcards but accepts literals and exprs', () => {
    const e = makeExpr({ kind: 'var', name: 'N' }, intCodec);
    expect(resolveTerm(intCodec, 2)).toEqual({ kind: 'num', value: 2 });
    expect(resolveTerm(intCodec, e)).toBe(e.term);
    expect(() => resolveTerm(intCodec, _ as unknown as number)).toThrow(CodecError);
  });
});
