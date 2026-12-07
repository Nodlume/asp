import { describe, it, expect } from 'vitest';
import {
  EvalError,
  arithmeticVars,
  compareGround,
  compareOp,
  compareTuple,
  evalTerm,
  expandTerm,
  groundEquals,
  groundKey,
  hasExpandableTerm,
  isBound,
  termToString,
  termVars,
  undo,
  unify,
  type Substitution,
} from './terms.js';
import type { BinOp, GroundTerm, Term } from './types.js';

const num = (value: number): GroundTerm => ({ kind: 'num', value });
const sym = (name: string): GroundTerm => ({ kind: 'sym', name });
const str = (value: string): GroundTerm => ({ kind: 'str', value });
const fn = (name: string, ...args: GroundTerm[]): GroundTerm => ({ kind: 'fn', name, args });
const v = (name: string, label?: string): Term => ({ kind: 'var', name, label });
const fnT = (name: string, ...args: Term[]): Term => ({ kind: 'fn', name, args });
const bin = (op: BinOp, left: Term, right: Term): Term => ({ kind: 'binop', op, left, right });
const range = (from: Term, to: Term): Term => ({ kind: 'range', from, to });
const pool = (...terms: Term[]): Term => ({ kind: 'pool', terms });

describe('termToString', () => {
  it('renders atoms, strings with escapes, and variables by label', () => {
    expect(termToString(num(-3))).toBe('-3');
    expect(termToString(sym('a'))).toBe('a');
    expect(termToString(str('a"b\\c\n\t'))).toBe('"a\\"b\\\\c\\n\\t"');
    expect(termToString(v('V1', 'X'))).toBe('X');
    expect(termToString(v('V1'))).toBe('V1');
  });

  it('renders functions, tuples, and arithmetic forms', () => {
    expect(termToString(fn('p'))).toBe('p');
    expect(termToString(fn('p', num(1), sym('a')))).toBe('p(1,a)');
    expect(termToString(fn('', num(1), num(2)))).toBe('(1,2)');
    expect(termToString(fn('', num(1)))).toBe('(1,)');
    expect(termToString(bin('+', v('X'), { kind: 'num', value: 1 }))).toBe('(X+1)');
    expect(termToString({ kind: 'neg', term: sym('a') })).toBe('-a');
    expect(termToString({ kind: 'abs', term: v('X') })).toBe('|X|');
    expect(termToString(range({ kind: 'num', value: 1 }, v('N')))).toBe('1..N');
    expect(termToString(pool({ kind: 'num', value: 1 }, { kind: 'num', value: 2 }))).toBe('(1;2)');
  });

  it('groundKey distinguishes a symbol from a same-looking string', () => {
    expect(groundKey(sym('a'))).not.toBe(groundKey(str('a')));
    expect(groundKey(fn('p', num(1)))).toBe('p(1)');
  });
});

describe('ground ordering', () => {
  it('orders num < sym < str < fn', () => {
    const sorted = [fn('f'), str('a'), sym('a'), num(5)].sort(compareGround);
    expect(sorted.map((g) => g.kind)).toEqual(['num', 'sym', 'str', 'fn']);
  });

  it('orders within a kind and functions by arity, then name, then args', () => {
    expect(compareGround(num(1), num(2))).toBeLessThan(0);
    expect(compareGround(sym('b'), sym('a'))).toBeGreaterThan(0);
    expect(compareGround(str('x'), str('x'))).toBe(0);
    expect(compareGround(fn('z', num(1)), fn('a', num(1), num(1)))).toBeLessThan(0);
    expect(compareGround(fn('a', num(1)), fn('b', num(1)))).toBeLessThan(0);
    expect(compareGround(fn('a', num(2)), fn('a', num(1)))).toBeGreaterThan(0);
  });

  it('compares tuples lexicographically with shorter prefixes first', () => {
    expect(compareTuple([num(1), num(2)], [num(1), num(3)])).toBeLessThan(0);
    expect(compareTuple([num(1)], [num(1), num(0)])).toBeLessThan(0);
    expect(compareTuple([], [])).toBe(0);
    expect(compareTuple([sym('a')], [num(9)])).toBeGreaterThan(0);
  });

  it('groundEquals and compareOp follow the total order', () => {
    expect(groundEquals(fn('p', num(1)), fn('p', num(1)))).toBe(true);
    expect(groundEquals(sym('a'), str('a'))).toBe(false);
    expect(compareOp('<', num(100), sym('a'))).toBe(true);
    expect(compareOp('>', fn('f'), str('z'))).toBe(true);
    expect(compareOp('=', num(1), num(1))).toBe(true);
    expect(compareOp('!=', num(1), num(2))).toBe(true);
    expect(compareOp('<=', num(2), num(2))).toBe(true);
    expect(compareOp('>=', num(1), num(2))).toBe(false);
  });
});

describe('evalTerm', () => {
  const sub: Substitution = new Map([['X', num(7)], ['S', sym('a')]]);

  it('evaluates arithmetic with variables', () => {
    expect(evalTerm(bin('+', v('X'), { kind: 'num', value: 3 }), sub)).toEqual(num(10));
    expect(evalTerm(bin('*', v('X'), { kind: 'num', value: 2 }), sub)).toEqual(num(14));
    expect(evalTerm({ kind: 'abs', term: { kind: 'neg', term: v('X') } }, sub)).toEqual(num(7));
  });

  it('truncates division toward zero and uses JS remainder and truncated power', () => {
    const n = (value: number): Term => ({ kind: 'num', value });
    expect(evalTerm(bin('/', n(-7), n(2)), sub)).toEqual(num(-3));
    expect(evalTerm(bin('\\', n(-7), n(3)), sub)).toEqual(num(-1));
    expect(evalTerm(bin('**', n(2), n(10)), sub)).toEqual(num(1024));
    expect(evalTerm(bin('**', n(2), n(-1)), sub)).toEqual(num(0));
  });

  it('evaluates function arguments and negates symbols and named functions', () => {
    expect(evalTerm(fnT('p', v('X'), bin('-', v('X'), { kind: 'num', value: 1 })), sub)).toEqual(fn('p', num(7), num(6)));
    expect(evalTerm({ kind: 'neg', term: v('S') }, sub)).toEqual(sym('-a'));
    expect(evalTerm({ kind: 'neg', term: fnT('p', v('X')) }, sub)).toEqual(fn('-p', num(7)));
  });

  it('throws EvalError for unbound variables, bad operands, zero divisors, and ranges/pools', () => {
    const n = (value: number): Term => ({ kind: 'num', value });
    expect(() => evalTerm(v('Y', 'Why'), sub)).toThrow(EvalError);
    expect(() => evalTerm(v('Y', 'Why'), sub)).toThrow(/unbound variable Why/);
    expect(() => evalTerm(bin('+', v('S'), n(1)), sub)).toThrow(/requires integers/);
    expect(() => evalTerm(bin('/', n(1), n(0)), sub)).toThrow(/division by zero/);
    expect(() => evalTerm(bin('\\', n(1), n(0)), sub)).toThrow(/modulo by zero/);
    expect(() => evalTerm({ kind: 'neg', term: { kind: 'str', value: 's' } }, sub)).toThrow(/cannot negate/);
    expect(() => evalTerm({ kind: 'neg', term: fnT('', n(1)) }, sub)).toThrow(EvalError);
    expect(() => evalTerm(range(n(1), n(2)), sub)).toThrow(EvalError);
    expect(() => evalTerm(pool(n(1)), sub)).toThrow(EvalError);
  });
});

describe('expandTerm', () => {
  const n = (value: number): Term => ({ kind: 'num', value });
  const sub: Substitution = new Map([['N', num(3)]]);

  it('expands ranges, including bounds computed from variables, and empty ranges', () => {
    expect(expandTerm(range(n(1), v('N')), sub)).toEqual([num(1), num(2), num(3)]);
    expect(expandTerm(range(n(5), n(4)), sub)).toEqual([]);
  });

  it('expands pools and takes the cross product inside function arguments', () => {
    expect(expandTerm(pool(n(1), sym2('a')), sub)).toEqual([num(1), sym('a')]);
    expect(expandTerm(fnT('p', range(n(1), n(2)), pool(sym2('a'), sym2('b'))), sub)).toEqual([
      fn('p', num(1), sym('a')),
      fn('p', num(1), sym('b')),
      fn('p', num(2), sym('a')),
      fn('p', num(2), sym('b')),
    ]);
  });

  it('evaluates plain terms to a single instance and propagates EvalError', () => {
    expect(expandTerm(bin('+', v('N'), n(1)), sub)).toEqual([num(4)]);
    expect(() => expandTerm(range(n(1), v('M')), sub)).toThrow(EvalError);
    expect(() => expandTerm(range(sym2('a'), n(2)), sub)).toThrow(/range requires integers/);
  });
});

function sym2(name: string): Term {
  return { kind: 'sym', name };
}

describe('variable analysis', () => {
  const n = (value: number): Term => ({ kind: 'num', value });

  it('hasExpandableTerm finds ranges and pools nested anywhere', () => {
    expect(hasExpandableTerm(n(1))).toBe(false);
    expect(hasExpandableTerm(fnT('p', v('X'), bin('+', n(1), n(2))))).toBe(false);
    expect(hasExpandableTerm(fnT('p', range(n(1), n(2))))).toBe(true);
    expect(hasExpandableTerm({ kind: 'abs', term: pool(n(1)) })).toBe(true);
    expect(hasExpandableTerm(bin('+', n(1), { kind: 'neg', term: pool(n(1)) }))).toBe(true);
  });

  it('termVars collects every variable ID, including in ranges and pools', () => {
    const t = fnT('p', v('X'), bin('+', v('Y'), n(1)), range(v('A'), v('B')), pool(v('X'), v('Z')));
    expect([...termVars(t)].sort()).toEqual(['A', 'B', 'X', 'Y', 'Z']);
    expect(termVars(n(1)).size).toBe(0);
  });

  it('termVars accumulates into a supplied set', () => {
    const out = new Set(['seed']);
    expect(termVars(v('X'), out)).toBe(out);
    expect([...out].sort()).toEqual(['X', 'seed']);
  });

  it('arithmeticVars ignores plain variables but includes those inside arithmetic', () => {
    expect([...arithmeticVars(fnT('p', v('X'), bin('+', v('Y'), n(1))))]).toEqual(['Y']);
    expect(arithmeticVars(v('X')).size).toBe(0);
    expect([...arithmeticVars(pool(v('X'), { kind: 'abs', term: v('Z') }))]).toEqual(['Z']);
    expect([...arithmeticVars(range(v('A'), n(3)))]).toEqual(['A']);
  });

  it('isBound requires every variable to have a binding', () => {
    const sub: Substitution = new Map([['X', num(1)]]);
    expect(isBound(fnT('p', v('X')), sub)).toBe(true);
    expect(isBound(fnT('p', v('X'), v('Y')), sub)).toBe(false);
    expect(isBound(n(1), new Map())).toBe(true);
  });
});

describe('unify and undo', () => {
  const n = (value: number): Term => ({ kind: 'num', value });

  it('binds fresh variables and records them on the trail', () => {
    const sub: Substitution = new Map();
    const trail: string[] = [];
    expect(unify(fnT('edge', v('X'), v('Y')), fn('edge', num(1), sym('b')), sub, trail)).toBe(true);
    expect(sub.get('X')).toEqual(num(1));
    expect(sub.get('Y')).toEqual(sym('b'));
    expect(trail).toEqual(['X', 'Y']);
  });

  it('enforces repeated variables and existing bindings', () => {
    const sub: Substitution = new Map();
    const trail: string[] = [];
    const pat = fnT('p', v('X'), v('X'));
    expect(unify(pat, fn('p', num(1), num(2)), sub, trail)).toBe(false);
    undo(sub, trail, 0);
    expect(unify(pat, fn('p', num(1), num(1)), sub, trail)).toBe(true);
    expect(trail).toEqual(['X']);
  });

  it('rejects mismatched kinds, names, arities, and constants', () => {
    const run = (p: Term, g: GroundTerm) => unify(p, g, new Map(), []);
    expect(run(n(1), num(1))).toBe(true);
    expect(run(n(1), sym('a'))).toBe(false);
    expect(run(sym2('a'), sym('a'))).toBe(true);
    expect(run(sym2('a'), str('a'))).toBe(false);
    expect(run({ kind: 'str', value: 's' }, str('s'))).toBe(true);
    expect(run(fnT('p', n(1)), fn('q', num(1)))).toBe(false);
    expect(run(fnT('p', n(1)), fn('p', num(1), num(2)))).toBe(false);
    expect(run(fnT('p', n(1)), num(1))).toBe(false);
  });

  it('evaluates arithmetic patterns against bound variables, failing quietly when unbound', () => {
    const sub: Substitution = new Map([['X', num(2)]]);
    expect(unify(bin('+', v('X'), n(1)), num(3), sub, [])).toBe(true);
    expect(unify(bin('+', v('X'), n(1)), num(4), sub, [])).toBe(false);
    expect(unify(bin('+', v('Q'), n(1)), num(3), sub, [])).toBe(false);
    expect(unify(bin('/', n(1), n(0)), num(0), sub, [])).toBe(false);
  });

  it('never unifies ranges or pools', () => {
    expect(unify(range(n(1), n(2)), num(1), new Map(), [])).toBe(false);
    expect(unify(pool(n(1)), num(1), new Map(), [])).toBe(false);
  });

  it('undo rolls back only bindings made after the mark', () => {
    const sub: Substitution = new Map();
    const trail: string[] = [];
    unify(v('A'), num(1), sub, trail);
    const mark = trail.length;
    unify(fnT('p', v('B'), v('C')), fn('p', num(2), num(3)), sub, trail);
    undo(sub, trail, mark);
    expect([...sub.keys()]).toEqual(['A']);
    expect(trail).toEqual(['A']);
  });
});
