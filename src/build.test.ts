import { describe, expect, it } from 'vitest';
import {
  abs,
  add,
  choice,
  count,
  countElements,
  elem,
  eq,
  fact,
  facts,
  forbid,
  given,
  gt,
  lit,
  lt,
  mod,
  neg,
  neq,
  not,
  pool,
  predicate,
  program,
  programToString,
  range,
  rule,
  ruleToString,
  ruleVarNames,
  sub,
  v,
} from './build.js';
import { CodecError, intCodec, strCodec } from './codec.js';
import type { PosAtomLiteral } from './types.js';

describe('variables', () => {
  it('allocates distinct identities even for identical labels', () => {
    const a = v.int('X');
    const b = v.int('X');
    expect(a.label).toBe('X');
    expect(a.id).not.toBe(b.id);
  });

  it('allocates counted and labelled variable groups', () => {
    const three = v.ints(3);
    expect(three).toHaveLength(3);
    expect(new Set(three.map((x) => x.id)).size).toBe(3);

    const [X, Y] = v.ints('X', 'Y');
    expect([X.label, Y.label]).toEqual(['X', 'Y']);
  });

  it('rejects invalid labels and counts', () => {
    expect(() => v.int('lower')).toThrow(CodecError);
    expect(() => v.ints(-1)).toThrow(CodecError);
    expect(() => v.ints(1.5)).toThrow(CodecError);
  });
});

describe('predicate', () => {
  it('builds atoms from literals and variables', () => {
    const edge = predicate('edge', intCodec, intCodec);
    const X = v.int('X');
    expect(edge.name).toBe('edge');
    expect(edge.arity).toBe(2);
    expect(ruleToString(fact(edge(1, 2)))).toBe('edge(1,2).');
    expect(ruleToString(rule(edge(X, 2)))).toBe('edge(X,2).');
  });

  it('supports zero-arity atoms and classical negation', () => {
    const flag = predicate('flag');
    const edge = predicate('edge', intCodec, intCodec);
    expect(ruleToString(fact(flag()))).toBe('flag.');
    expect(ruleToString(fact(edge.neg(1, 2)))).toBe('-edge(1,2).');
  });

  it('rejects bad names and wrong arity', () => {
    expect(() => predicate('Bad', intCodec)).toThrow(CodecError);
    expect(() => predicate('not')).toThrow(CodecError);
    const p = predicate('p', intCodec) as unknown as (...args: unknown[]) => unknown;
    expect(() => p(1, 2)).toThrow(/expects 1 argument, got 2/);
  });
});

describe('term expressions', () => {
  it('lit encodes through the codec', () => {
    expect(lit(strCodec, 'hi').term).toEqual({ kind: 'str', value: 'hi' });
    expect(() => lit(intCodec, 1.5)).toThrow(CodecError);
  });

  it('renders ranges, pools and arithmetic', () => {
    const p = predicate('p', intCodec);
    const X = v.int('X');
    expect(ruleToString(fact(p(range(1, 3))))).toBe('p(1..3).');
    expect(ruleToString(fact(p(pool(intCodec, 1, 2))))).toBe('p((1;2)).');
    expect(ruleToString(rule(p(add(X, 1)), p(X)))).toBe('p((X+1)) :- p(X).');
    expect(ruleToString(rule(p(mod(X, 2)), p(sub(X, 1))))).toBe('p((X\\2)) :- p((X-1)).');
    expect(ruleToString(rule(p(abs(X)), p(X)))).toBe('p(|X|) :- p(X).');
  });

  it('folds negation of constants and keeps it symbolic for variables', () => {
    expect(neg(5).term).toEqual({ kind: 'num', value: -5 });
    const X = v.int('X');
    expect(neg(X).term.kind).toBe('neg');
  });

  it('pool collapses a single item and rejects empty/untyped input', () => {
    expect(pool(intCodec, 7).term).toEqual({ kind: 'num', value: 7 });
    expect(() => (pool as unknown as () => unknown)()).toThrow(CodecError);
    expect(() => (pool as unknown as (x: unknown) => unknown)('a')).toThrow(CodecError);
  });
});

describe('literals and comparisons', () => {
  it('renders comparisons with typed expressions on either side', () => {
    const X = v.int('X');
    expect(ruleToString(forbid(gt(X, 1)))).toBe(':- X > 1.');
    expect(ruleToString(forbid(neq(3, X)))).toBe(':- 3 != X.');
    expect(ruleToString(forbid(eq(1, 2)))).toBe(':- 1 = 2.');
  });

  it('rejects comparisons with no typed expression', () => {
    const bad = lt as unknown as (a: unknown, b: unknown) => unknown;
    expect(() => bad('a', 'b')).toThrow(CodecError);
  });

  it('negates positive atoms and refuses double negation', () => {
    const p = predicate('p', intCodec);
    const X = v.int('X');
    const negated = not(p(X));
    expect(negated.negated).toBe(true);
    expect(ruleToString(forbid(p(X), negated))).toBe(':- p(X), not p(X).');
    expect(() => not(negated as unknown as PosAtomLiteral)).toThrow(/not not/);
  });
});

describe('#count aggregates', () => {
  const p = predicate('p', intCodec);

  it('normalises strict bounds into inclusive ones', () => {
    const X = v.int('X');
    expect(ruleToString(forbid(count(X, p(X)).lt(5)))).toBe(':- #count{ X : p(X) } <= 4.');
    expect(ruleToString(forbid(count(X, p(X)).gt(2)))).toBe(':- 3 <= #count{ X : p(X) }.');
  });

  it('supports eq, neq, between, and variable bounds', () => {
    const X = v.int('X');
    const N = v.int('N');
    expect(ruleToString(forbid(count(X, p(X)).eq(N)))).toBe(':- N <= #count{ X : p(X) } <= N.');
    expect(ruleToString(forbid(count(X, p(X)).neq(2)))).toBe(':- not 2 <= #count{ X : p(X) } <= 2.');
    expect(ruleToString(forbid(count(X, p(X)).between(1, 3)))).toBe(':- 1 <= #count{ X : p(X) } <= 3.');
    expect(ruleToString(forbid(count(X, p(X)).lt(N)))).toBe(':- #count{ X : p(X) } <= (N-1).');
  });

  it('builds multi-element aggregates and validates tuples', () => {
    const X = v.int('X');
    const Y = v.int('Y');
    const agg = countElements([elem(X, p(X)), elem([X, Y])]).gte(1);
    expect(ruleToString(forbid(agg))).toBe(':- 1 <= #count{ X : p(X); X,Y }.');
    expect(() => elem([])).toThrow(CodecError);
    expect(() => elem([3 as unknown as typeof X])).toThrow(CodecError);
  });

  it('can be negated via not()', () => {
    const X = v.int('X');
    const negated = not(count(X, p(X)).gte(1));
    expect(negated.negated).toBe(true);
  });
});

describe('rules and programs', () => {
  const edge = predicate('edge', intCodec, intCodec);
  const path = predicate('path', intCodec, intCodec);

  it('renders a recursive rule and chains .when without mutating the original', () => {
    const [X, Y, Z] = v.ints('X', 'Y', 'Z');
    const base = rule(path(X, Z), edge(X, Y));
    const extended = base.when(path(Y, Z));
    expect(ruleToString(base)).toBe('path(X,Z) :- edge(X,Y).');
    expect(extended.text).toBe('path(X,Z) :- edge(X,Y), path(Y,Z).');
    expect(base.body).toHaveLength(1);
  });

  it('expands bulk facts from tuples and from atoms', () => {
    const rules = facts(edge, [
      [1, 2],
      [2, 3],
    ]);
    expect(rules.map((r) => r.text)).toEqual(['edge(1,2).', 'edge(2,3).']);
    expect(facts(edge(5, 6), path(7, 8)).map((r) => r.text)).toEqual(['edge(5,6).', 'path(7,8).']);
  });

  it('renders choice rules with bounds, conditions and bodies', () => {
    const p = predicate('p', intCodec);
    const q = predicate('q', intCodec);
    const X = v.int('X');
    expect(ruleToString(choice([given(p(X), q(X))], { min: 1, max: 2 }).when(q(X)))).toBe('1 { p(X) : q(X) } 2 :- q(X).');
    expect(ruleToString(choice([p(1), p(2)], { exact: 1 }))).toBe('1 { p(1); p(2) } 1.');
    expect(ruleToString(choice([p(1)]))).toBe('{ p(1) }.');
  });

  it('renders integrity constraints and the empty-rule edge case', () => {
    const p = predicate('p', intCodec);
    const X = v.int('X');
    expect(ruleToString(forbid(p(X)))).toBe(':- p(X).');
    expect(ruleToString(forbid())).toBe(':-.');
  });

  it('normalises program inputs and renders #show directives', () => {
    const rules = [facts(edge, [[1, 2]]), fact(path(1, 2))];
    const flat = program(rules);
    expect(flat.shows).toBeNull();
    expect(flat.rules.map((r) => r.text)).toEqual(['edge(1,2).', 'path(1,2).']);

    expect(programToString({ rules, show: [path] })).toBe('edge(1,2).\npath(1,2).\n#show path/2.');
    expect(programToString({ rules, show: [] })).toBe('edge(1,2).\npath(1,2).\n#show.');
    expect(programToString({ rules, show: null })).toBe('edge(1,2).\npath(1,2).');
    // a normalised Program round-trips
    expect(programToString(program({ rules, show: [edge] }))).toBe('edge(1,2).\npath(1,2).\n#show edge/2.');
  });
});

describe('variable naming', () => {
  const p = predicate('p', intCodec, intCodec);

  it('disambiguates distinct variables sharing a label', () => {
    const a = v.int('X');
    const b = v.int('X');
    const r = rule(p(a, b), p(b, a));
    expect(ruleToString(r)).toBe('p(X,X_2) :- p(X_2,X).');
    const names = ruleVarNames(r);
    expect(names.get(a.id)).toBe('X');
    expect(names.get(b.id)).toBe('X_2');
  });

  it('renders unlabelled variables by id-independent labels and wildcards as _', () => {
    const anon = v.int();
    const r = rule(p(anon, 1));
    expect(ruleToString(r)).toBe(`p(${anon.label},1).`);
  });
});
