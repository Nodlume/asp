import { describe, expect, it } from 'vitest';
import {
  CodecError,
  EvalError,
  GroundError,
  SolveError,
  answerSets,
  choice,
  count,
  countElements,
  div,
  elem,
  eq,
  evalTerm,
  expandTerm,
  fact,
  facts,
  forbid,
  given,
  ground,
  groundKey,
  groundToString,
  isExpr,
  isWildcard,
  _,
  not,
  pool,
  pow,
  predicate,
  program,
  programToString,
  range,
  rule,
  ruleToString,
  solve,
  t,
  v,
  type Codec,
  type GRule,
  type GroundTerm,
} from './index.js';

describe('asp security regressions', () => {
  it('encodes custom object values through Codec in facts() without trusting unbranded Expr/Wildcard shapes (bulk-codec)', () => {
    interface Payload {
      kind: string;
      term?: unknown;
      codec?: unknown;
      tag: string;
    }
    const payloadCodec: Codec<Payload> = {
      encode: (val) => ({ kind: 'str', value: val.tag }),
      decode: (term) => {
        if (term.kind !== 'str') throw new CodecError('expected str');
        return { kind: 'payload', tag: term.value };
      },
    };
    const log = predicate('log', payloadCodec);
    const spoofedExpr: Payload = {
      kind: 'expr',
      term: { kind: 'var', name: 'X', label: 'X' },
      codec: t.str,
      tag: 'safe_expr_payload',
    };
    const spoofedWildcard: Payload = {
      kind: 'wildcard',
      tag: 'safe_wildcard_payload',
    };

    expect(isExpr(spoofedExpr)).toBe(false);
    const res = answerSets([facts(log, [[spoofedExpr], [spoofedWildcard]]), fact(log(spoofedExpr))], { models: 0 });
    expect(res.models).toHaveLength(1);
    expect(res.models[0].get(log)).toEqual([[{ kind: 'payload', tag: 'safe_expr_payload' }], [{ kind: 'payload', tag: 'safe_wildcard_payload' }]]);
  });

  it('evaluates bound variable equality against range and pool terms regardless of literal order (range-equality)', () => {
    const p = predicate('p', t.int);
    const X = v.int('X');

    const m1 = answerSets([choice([p(1), p(6)]), forbid(p(X), eq(X, range(1, 5)))], { models: 0 });
    const m2 = answerSets([choice([p(1), p(6)]), forbid(eq(X, range(1, 5)), p(X))], { models: 0 });
    const m3 = answerSets([choice([p(1), p(6)]), forbid(p(X), eq(range(1, 5), X))], { models: 0 });
    const m4 = answerSets([choice([p(1), p(6)]), forbid(p(X), eq(X, pool(1, 2, 3)))], { models: 0 });

    const expected = ['', 'p(6)'];
    expect(m1.models.map((m) => m.toString()).sort()).toEqual(expected);
    expect(m2.models.map((m) => m.toString()).sort()).toEqual(expected);
    expect(m3.models.map((m) => m.toString()).sort()).toEqual(expected);
    expect(m4.models.map((m) => m.toString()).sort()).toEqual(expected);
  });

  it('isolates EvalError inside aggregate and choice elements without dropping the enclosing rule (element-errors)', () => {
    const d = predicate('d', t.int);
    const q = predicate('q', t.int);
    const chosen = predicate('chosen', t.int);
    const X = v.int('X');

    // X = 0 causes 1 / X inside `not q(1 / X)` to throw EvalError, which must skip ONLY the X=0 element,
    // keeping X=1 and X=2 so #count >= 2 fires the integrity constraint!
    const aggRes = answerSets(
      [
        facts(d, [[0], [1], [2]]),
        forbid(count(X, d(X), not(q(div(1, X)))).gte(2)),
      ],
      { models: 0 },
    );
    expect(aggRes.satisfiable).toBe(false);

    // Choice head element with division by zero skips X=0 while preserving X=1
    const choiceRes = answerSets(
      [
        facts(d, [[0], [1]]),
        choice([given(chosen(div(10, X)), d(X))], { exact: 1 }),
      ],
      { models: 0 },
    );
    expect(choiceRes.models.map((m) => m.toString())).toEqual(['chosen(10) d(0) d(1)']);
  });

  it('enforces grounding step/expansion budgets before materializing huge ranges or products (range-budget)', () => {
    const p = predicate('p', t.int);
    const X = v.int('X');

    const start = performance.now();
    expect(() => ground([rule(p(range(1, 100_000_000)))], { maxAtoms: 50 })).toThrow(GroundError);
    expect(() => ground([forbid(eq(X, range(1, 100_000_000)), p(X))], { maxAtoms: 50 })).toThrow(GroundError);
    expect(performance.now() - start).toBeLessThan(200);
  });

  it('enforces safe-integer arithmetic and terminates on MAX_SAFE_INTEGER range endpoints (arithmetic-domain)', () => {
    const p = predicate('p', t.int);
    const X = v.int('X');

    expect(() =>
      evalTerm(
        { kind: 'binop', op: '**', left: { kind: 'num', value: 2 }, right: { kind: 'num', value: 53 } },
        new Map(),
      ),
    ).toThrow(EvalError);
    expect(() =>
      evalTerm(
        { kind: 'binop', op: '+', left: { kind: 'num', value: Number.MAX_SAFE_INTEGER }, right: { kind: 'num', value: 1 } },
        new Map(),
      ),
    ).toThrow(EvalError);

    // Unsafe 2**53 in a rule range skips the invalid rule instance rather than hanging forever
    const res = answerSets([rule(p(range(pow(2, 53), pow(2, 53))))], { models: 0 });
    expect(res.models.map((m) => m.toString())).toEqual(['']);

    // Singleton range at MAX_SAFE_INTEGER terminates after 1 iteration
    expect(
      expandTerm(
        { kind: 'range', from: { kind: 'num', value: Number.MAX_SAFE_INTEGER }, to: { kind: 'num', value: Number.MAX_SAFE_INTEGER } },
        new Map(),
      ),
    ).toEqual([{ kind: 'num', value: Number.MAX_SAFE_INTEGER }]);
    expect(X).toBeDefined();
  });

  it('validates raw GroundTerms in t.term and ShowSignature / AST identifiers in Clingo printers (export-identifiers)', () => {
    expect(() => t.term.encode({ kind: 'sym', name: 'a.\n:- true' })).toThrow(CodecError);
    expect(() => t.term.encode({ kind: 'fn', name: 'BadName', args: [] })).toThrow(CodecError);
    expect(() => t.term.encode({ kind: 'num', value: Number.NaN })).toThrow(CodecError);

    expect(() =>
      program({
        rules: [],
        show: [{ name: 'ok.\n#show secret', arity: 0 }],
      }),
    ).toThrow(CodecError);

    expect(() =>
      programToString({
        rules: [],
        shows: [{ name: 'bad name', arity: 0 }],
      }),
    ).toThrow(CodecError);

    expect(() =>
      ruleToString({
        head: { kind: 'atom', atom: { name: 'bad.\np', args: [] } },
        body: [],
      }),
    ).toThrow(CodecError);
  });

  it('counts distinct chosen head atoms rather than satisfied condition instances in choice bounds (choice-cardinality)', () => {
    const q = predicate('q', t.int);
    const pick = predicate('pick', t.sym('a', 'b'));
    const X = v.int('X');

    // `pick(a)` has two true conditions q(1) and q(2), so choosing ONLY pick(a) is 1 atom, NOT 2!
    const exact2 = answerSets(
      [
        facts(q, [[1], [2]]),
        choice([given(pick('a'), q(X))], { exact: 2 }),
      ],
      { models: 0 },
    );
    expect(exact2.satisfiable).toBe(false);

    const exact1 = answerSets(
      [
        facts(q, [[1], [2]]),
        choice([given(pick('a'), q(X))], { exact: 1 }),
      ],
      { models: 0 },
    );
    expect(exact1.models).toHaveLength(1);
    expect(exact1.models[0].has(pick, 'a')).toBe(true);
  });

  it('rejects classically contradictory answer sets containing both p(...) and -p(...) (classical-consistency)', () => {
    const p = predicate('p', t.int);
    const contrad = answerSets([fact(p(1)), fact(p.neg(1))], { models: 0 });
    expect(contrad.satisfiable).toBe(false);

    const choiceConsistent = answerSets([choice([p(1), p.neg(1)])], { models: 0 });
    expect(choiceConsistent.models.map((m) => m.toString()).sort()).toEqual(['', '-p(1)', 'p(1)']);
  });

  it('keeps 0-arg function GroundTerms distinct from same-named symbols across grounding, aggregates, and model.has (atom-identity)', () => {
    const holder = predicate('holder', t.term);
    const both = predicate('both');
    const symA: GroundTerm = { kind: 'sym', name: 'a' };
    const fnA: GroundTerm = { kind: 'fn', name: 'a', args: [] };
    const T = v(t.term, 'T');

    expect(groundKey(symA)).not.toBe(groundKey(fnA));

    const res = answerSets(
      [
        fact(holder(symA)),
        fact(holder(fnA)),
        rule(both(), count(T, holder(T)).eq(2)),
      ],
      { models: 0 },
    );
    expect(res.models).toHaveLength(1);
    const m = res.models[0];
    expect(m.has(both)).toBe(true);
    expect(m.has(holder, symA)).toBe(true);
    expect(m.has(holder, fnA)).toBe(true);

    const onlySym = answerSets([fact(holder(symA))], { models: 0 }).models[0];
    expect(onlySym.has(holder, symA)).toBe(true);
    expect(onlySym.has(holder, fnA)).toBe(false);
  });

  it('preserves valid stable models when recursive #count aggregates have sufficient founded witnesses alongside unfounded ones (aggregate-support)', () => {
    const base = predicate('base');
    const p = predicate('p');
    const u = predicate('u');

    const K1 = v.int('K1');
    const K2 = v.int('K2');
    const validRecursive = answerSets(
      [
        fact(base()),
        rule(p(), countElements([elem(K1, eq(K1, 1), base()), elem(K2, eq(K2, 2), p())]).gte(1)),
      ],
      { models: 0 },
    );
    expect(validRecursive.satisfiable).toBe(true);
    expect(validRecursive.models.map((m) => m.toString())).toEqual(['base p']);

    // Purely self-supporting positive cycle through #count is still rejected!
    const K3 = v.int('K3');
    const pureCycle = answerSets([choice([u()]), forbid(not(p())), rule(p(), countElements([elem(K3, eq(K3, 1), p())]).gte(1))], {
      models: 0,
    });
    expect(pureCycle.satisfiable).toBe(false);

    // Default-negated #count / .neq(1) has no positive unfoundedness dependencies (matches Clingo / Ferraris reduct: {base} and {base, p})
    const negCount = answerSets(
      [
        fact(base()),
        rule(p(), countElements([elem(K1, eq(K1, 1), base()), elem(K2, eq(K2, 2), p())]).neq(1)),
      ],
      { models: 0 },
    );
    expect(negCount.models.map((m) => m.toString()).sort()).toEqual(['base', 'base p']);

    // Multi-node SCC (p <-> q <-> r) with external witness in #count >= 1 keeps valid model while rejecting unfounded cycle
    const q = predicate('q');
    const r = predicate('r');
    const sccSupported = answerSets(
      [
        choice([base()]),
        rule(p(), q()),
        rule(q(), r()),
        rule(r(), countElements([elem(K1, eq(K1, 1), base()), elem(K2, eq(K2, 2), p())]).gte(1)),
      ],
      { models: 0 },
    );
    expect(sccSupported.models.map((m) => m.toString()).sort()).toEqual(['', 'base p q r']);
  });

  it('enforces maxVars budget before unary counter network exhausts memory (counter-budget)', () => {
    const p = predicate('p', t.int);
    expect(() =>
      answerSets([choice([p(range(1, 400))], { exact: 200 })], {
        maxVars: 5_000,
      }),
    ).toThrow(SolveError);
  });

  it('handles deep positive dependency cycles iteratively without overflowing the call stack (stack-graph)', () => {
    const depth = 15_000;
    const atoms = Array.from({ length: depth }, (_, i) => ({
      id: i,
      name: 'p',
      args: [{ kind: 'num' as const, value: i }],
      key: `p(${i})`,
    }));
    const rules: GRule[] = atoms.map((_, i) => ({
      head: i,
      choice: null,
      body: [{ atom: (i + 1) % depth, neg: false }],
    }));
    // Force SAT to try all 15,000 atoms true so unfoundedSet + sccs() traverse the full 15,000-deep cycle!
    rules.push({ head: null, choice: null, body: [{ atom: 0, neg: true }] });

    const res = solve({ atoms, rules, shows: null }, { models: 0 });
    expect(res.satisfiable).toBe(false);
    expect(res.stats.loopFormulas).toBeGreaterThanOrEqual(1);
  });

  it('enforces private singleton identity on isWildcard and streams head range expansion against maxAtoms without pre-allocation', () => {
    expect(isWildcard(_)).toBe(true);
    expect(isWildcard({ kind: 'wildcard' })).toBe(false);

    const p = predicate('p', t.int);
    expect(() => ground([fact(p(range(1, 50_000_000)))], { maxAtoms: 15 })).toThrow(/more than 15 ground atoms/);

    const p2 = predicate('p2', t.int, t.int);
    // Empty companion range produces 0 atoms in O(1) without expanding the huge first range
    const gp = ground([fact(p2(range(1, 50_000_000), range(5, 2)))], { maxAtoms: 15 });
    expect(gp.atoms).toHaveLength(0);
  });

  it('isolates undefined arithmetic alternatives inside pool() terms, validates program() inputs, and renders empty constraints in groundToString()', () => {
    const d = predicate('d', t.int);
    const p = predicate('p', t.int);
    const r = predicate('r');
    const [X, Y] = v.ints('X', 'Y');

    // Undefined 10 / 0 inside pool(div(10, X), 1) skips only 10 / 0 while keeping alternative 1 so forbid() fires!
    const poolConstraint = answerSets(
      [
        facts(d, [[0]]),
        fact(p(1)),
        forbid(d(X), eq(Y, pool(div(10, X), 1)), p(Y)),
      ],
      { models: 0 },
    );
    expect(poolConstraint.satisfiable).toBe(false);

    const poolHead = answerSets([fact(p(pool(div(10, 0), 5)))], { models: 0 });
    expect(poolHead.models.map((m) => m.toString())).toEqual(['p(5)']);

    expect(() => program(null as unknown as never)).toThrow(CodecError);
    expect(() => program(42 as unknown as never)).toThrow(CodecError);

    // `forbid(not(r()))` where `r` is underivable simplifies to an empty-body integrity constraint `:-.`
    const emptyConstraint = ground([forbid(not(r()))]);
    expect(groundToString(emptyConstraint)).toBe(':-.');
  });
});
