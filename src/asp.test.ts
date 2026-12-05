import { describe, expect, expectTypeOf, it } from 'vitest';
import {
  CodecError,
  GroundError,
  SatSolver,
  _,
  abs,
  add,
  answerSets,
  choice,
  compareGround,
  count,
  countElements,
  div,
  elem,
  eq,
  evalTerm,
  fact,
  facts,
  forbid,
  given,
  ground,
  groundToString,
  gt,
  gte,
  lt,
  lte,
  mod,
  mul,
  neg,
  neq,
  not,
  pool,
  pow,
  predicate,
  program,
  programToString,
  range,
  rule,
  ruleToString,
  sub,
  t,
  termToString,
  v,
  type GroundTerm,
  type Infer,
  type ProgramInput,
} from './index.js';

const sets = (input: ProgramInput, opts: Parameters<typeof answerSets>[1] = {}) =>
  answerSets(input, { models: 0, ...opts }).models.map((m) => m.symbols.join(' ')).sort();

describe('codecs and builders', () => {
  it('encodes, decodes, and validates primitive and enum codecs', () => {
    const Color = t.sym('r', 'g', 'b');
    expect(Color.values).toEqual(['r', 'g', 'b']);
    expect(Color.encode('g')).toEqual({ kind: 'sym', name: 'g' });
    expect(Color.decode({ kind: 'sym', name: 'b' })).toBe('b');
    expect(() => Color.encode('yellow' as 'r')).toThrow(CodecError);
    expect(() => Color.decode({ kind: 'sym', name: 'yellow' })).toThrow(CodecError);

    expect(t.int.encode(-42)).toEqual({ kind: 'num', value: -42 });
    expect(() => t.int.encode(1.5)).toThrow(CodecError);
    expect(() => t.int.decode({ kind: 'sym', name: 'a' })).toThrow(CodecError);

    expect(t.str.encode('hi "there"\n')).toEqual({ kind: 'str', value: 'hi "there"\n' });
    expect(t.bool.encode(true)).toEqual({ kind: 'sym', name: 'true' });
    expect(t.bool.decode({ kind: 'sym', name: 'false' })).toBe(false);

    const openSym = t.sym();
    expect(openSym.encode('alpha_1')).toEqual({ kind: 'sym', name: 'alpha_1' });
    expect(() => openSym.encode('Upper')).toThrow(CodecError);
    expect(() => openSym.encode('not')).toThrow(CodecError);
    expect(() => predicate('BadName')).toThrow(CodecError);
    expect(() => v.int('lowercase')).toThrow(CodecError);
  });

  it('supports tuple and compound function codecs as both codecs and term builders', () => {
    const Color = t.sym('r', 'g', 'b');
    const Pair = t.fn('pair', t.int, Color);
    const Coord = t.tuple(t.int, t.int);
    const item = predicate('item', Pair);
    const at = predicate('at', Coord);
    const hit = predicate('hit', Color);

    const X = v.int('X');
    const C = v(Color, 'C');

    const res = answerSets([
      fact(item([1, 'r'])),
      fact(item([2, 'b'])),
      fact(at([10, 20])),
      rule(hit(C), item(Pair(X, C)), gt(X, 1)),
    ]);

    const m = res.models[0];
    expectTypeOf(m.get(item)).toEqualTypeOf<[[number, 'r' | 'g' | 'b']][]>();
    expect(m.get(item)).toEqual([[[1, 'r']], [[2, 'b']]]);
    expect(m.get(at)).toEqual([[[10, 20]]]);
    expect(m.get(hit)).toEqual([['b']]);
    expect(m.has(item, [1, 'r'])).toBe(true);
    expect(m.has(item, [1, 'g'])).toBe(false);
  });

  it('isolates distinct Var instances even when given identical labels', () => {
    const p = predicate('p', t.int);
    const pair = predicate('pair', t.int, t.int);
    const X1 = v.int('X');
    const X2 = v.int('X');

    const r = rule(pair(X1, X2), p(X1), p(X2));
    expect(ruleToString(r)).toBe('pair(X,X_2) :- p(X), p(X_2).');

    const res = answerSets([fact(p(range(1, 2))), r], { models: 0 });
    expect(res.models[0].get(pair)).toEqual([
      [1, 1],
      [1, 2],
      [2, 1],
      [2, 2],
    ]);
  });

  it('treats each "_" wildcard occurrence as an independent anonymous variable', () => {
    const q = predicate('q', t.int, t.int);
    const r = predicate('r', t.int);
    const p = predicate('p', t.int);
    const anyQ = predicate('any_q');
    const X = v.int('X');

    const r1 = rule(p.neg(X), q(X, _), not(r.neg(_)));
    expect(ruleToString(r1)).toBe('-p(X) :- q(X,_), not -r(_).');

    // `q(_, _)` must match `q(1, 2)` because the two `_` wildcards do not unify with each other.
    const res = answerSets([fact(q(1, 2)), rule(anyQ(), q(_, _))]);
    expect(res.models[0].has(anyQ)).toBe(true);
  });

  it('renders complete programs in Clingo syntax via programToString', () => {
    const node = predicate('node', t.int);
    const edge = predicate('edge', t.int, t.int);
    const chosen = predicate('in', t.int);
    const reach = predicate('reach', t.int);
    const out = predicate('out', t.int);
    const [X, Y] = v.ints('X', 'Y');

    const prog = program({
      rules: [
        fact(node(range(1, 3))),
        fact(edge(1, pool(2, 3))),
        choice([given(chosen(X), node(X))], { exact: 2 }),
        rule(reach(X), chosen(X), not(out(X)), neq(X, 2), count(Y, edge(X, Y)).gte(1)),
        forbid(count(X, chosen(X)).gt(2)),
      ],
      show: [chosen],
    });

    const text = programToString(prog);
    expect(text).toContain('node(1..3).');
    expect(text).toContain('edge(1,(2;3)).');
    expect(text).toContain('2 { in(X) : node(X) } 2.');
    expect(text).toContain('reach(X) :- in(X), not out(X), X != 2, 1 <= #count{ Y : edge(X,Y) }.');
    expect(text).toContain(':- 3 <= #count{ X : in(X) }.');
    expect(text).toContain('#show in/1.');
  });
});

describe('terms', () => {
  const n = (value: number): GroundTerm => ({ kind: 'num', value });
  const s = (name: string): GroundTerm => ({ kind: 'sym', name });

  it('orders integers before symbols before strings before functions', () => {
    const f: GroundTerm = { kind: 'fn', name: 'f', args: [n(1)] };
    expect(compareGround(n(5), s('a'))).toBeLessThan(0);
    expect(compareGround(s('b'), s('a'))).toBeGreaterThan(0);
    expect(compareGround(s('z'), { kind: 'str', value: 'a' })).toBeLessThan(0);
    expect(compareGround(f, s('zz'))).toBeGreaterThan(0);
    expect(termToString(f)).toBe('f(1)');
  });

  it('evaluates integer arithmetic operators', () => {
    const [X, Y, Z, W, N] = v.ints('X', 'Y', 'Z', 'W', 'N');
    const out = predicate('out', t.int, t.int, t.int, t.int, t.int);
    const res = answerSets([
      rule(
        out(X, Y, Z, W, N),
        eq(X, div(7, 2)),
        eq(Y, mod(7, 2)),
        eq(Z, pow(2, 3)),
        eq(W, abs(sub(3, 10))),
        eq(N, neg(add(2, 3))),
      ),
    ]);
    expect(res.models[0].get(out)).toEqual([[3, 1, 8, 7, -5]]);

    // Division by zero skips that rule instance rather than crashing.
    const d = predicate('d', t.int);
    const safe = predicate('safe', t.int);
    const K = v.int('K');
    const resDiv = answerSets([facts(d, [[0], [2]]), rule(safe(div(10, K)), d(K))]);
    expect(resDiv.models[0].get(safe)).toEqual([[5]]);

    // Direct evalTerm check on AST nodes.
    const subMap = new Map<string, GroundTerm>();
    expect(evalTerm(mul(6, 7).term, subMap)).toEqual({ kind: 'num', value: 42 });
  });
});

describe('grounder', () => {
  it('expands ranges and joins', () => {
    const p = predicate('p', t.int);
    const q = predicate('q', t.int, t.int);
    const [X, Y] = v.ints('X', 'Y');
    const gp = ground([fact(p(range(1, 3))), rule(q(X, Y), p(X), p(Y), lt(X, Y))]);
    const text = groundToString(gp);
    expect(gp.atoms.map((a) => a.key).sort()).toEqual(['p(1)', 'p(2)', 'p(3)', 'q(1,2)', 'q(1,3)', 'q(2,3)']);
    expect(text).toContain('q(1,2) :- p(1), p(2).');
  });

  it('binds variables through assignments and arithmetic', () => {
    const p = predicate('p', t.int);
    const r = predicate('r', t.int);
    const s = predicate('s', t.int);
    const [X, Y] = v.ints('X', 'Y');
    const gp = ground([facts(p(1), p(2)), rule(r(Y), p(X), eq(Y, mul(X, 10))), rule(s(add(X, 1)), p(X))]);
    const keys = gp.atoms.map((a) => a.key);
    expect(keys).toContain('r(20)');
    expect(keys).toContain('s(3)');
  });

  it('drops negative literals on underivable atoms', () => {
    const p = predicate('p');
    const q = predicate('q');
    const r = predicate('r');
    const gp = ground([rule(p(), not(q())), rule(q(), r())]);
    expect(groundToString(gp)).toBe('p.');
  });

  it('rejects unsafe rules and misplaced ranges/pools statically', () => {
    const p = predicate('p', t.int);
    const q = predicate('q', t.int);
    const q0 = predicate('q0');
    const r = predicate('r', t.int);
    const r2 = predicate('r2', t.int, t.int);
    const node = predicate('node', t.int);
    const hc = predicate('hc', t.int, t.int);
    const c = predicate('c');
    const c1 = predicate('c1', t.int);
    const [X, Y] = v.ints('X', 'Y');

    expect(() => ground([rule(p(X), not(q(X)))])).toThrow(/unsafe rule.*X/);
    expect(() => ground([rule(p(X), q(Y), gt(X, Y))])).toThrow(/unsafe/);
    expect(() => ground([rule(p(X), q0())])).toThrow(/unsafe/);
    expect(() => ground([forbid(node(X), not(hc(X, _)))])).toThrow(/unsafe rule: variable _/);
    expect(() => ground([choice([given(p(X), q(Y))])])).toThrow(/unsafe/);
    expect(() => ground([rule(c(), count(X, q(Y)).gt(0))])).toThrow(/unsafe/);
    expect(() => ground([rule(c(), p(range(1, 3)))])).toThrow(GroundError);

    // Safe variants (including `=` expansion over a range).
    expect(() => ground([rule(p(X), q(X), not(r(X)), eq(Y, add(X, 1)), gt(Y, 0))])).not.toThrow();
    expect(() => ground([rule(c1(Y), q(Y), count(X, r2(X, Y)).gt(0))])).not.toThrow();
    expect(() => ground([rule(p(X), eq(X, range(1, 3)))])).not.toThrow();
  });

  it('expands pools in heads and facts', () => {
    const Color = t.sym('r', 'g', 'b');
    const AB = t.sym('a', 'b');
    const color = predicate('color', Color);
    const p = predicate('p', t.int, AB);
    const gp = ground([fact(color(Color.pool())), fact(p(1, AB.pool()))]);
    expect(gp.atoms.map((a) => a.key).sort()).toEqual(['color(b)', 'color(g)', 'color(r)', 'p(1,a)', 'p(1,b)']);
  });

  it('guards against infinite programs', () => {
    const p = predicate('p', t.int);
    const X = v.int('X');
    expect(() => ground([fact(p(1)), rule(p(add(X, 1)), p(X))], { maxAtoms: 100 })).toThrow(/100 ground atoms/);
  });

  it('grounds choice conditions and aggregates with local variables', () => {
    const n = predicate('n', t.int);
    const chosen = predicate('in', t.int);
    const c = predicate('c');
    const X = v.int('X');
    const gp = ground([
      fact(n(range(1, 3))),
      choice([given(chosen(X), n(X))]),
      rule(c(), count(X, chosen(X)).eq(2)),
    ]);
    const text = groundToString(gp);
    expect(text).toContain('{ in(1) : n(1); in(2) : n(2); in(3) : n(3) }');
    expect(text).toMatch(/c :- 2 <= #count\{1 : in\(1\); 2 : in\(2\); 3 : in\(3\)\} <= 2\./);
  });
});

describe('sat', () => {
  it('solves and reports unsat', () => {
    const s = new SatSolver();
    const a = s.newVar();
    const b = s.newVar();
    s.addClause([a, b]);
    s.addClause([-a, b]);
    expect(s.solve()).toBe(true);
    expect(s.value(b)).toBe(true);
    s.addClause([-b]);
    expect(s.solve()).toBe(false);
  });

  it('handles a pigeonhole instance (4 pigeons, 3 holes) as unsat', () => {
    const s = new SatSolver();
    const vars: number[][] = [];
    for (let p = 0; p < 4; p++) {
      vars.push([]);
      for (let h = 0; h < 3; h++) vars[p].push(s.newVar());
    }
    for (let p = 0; p < 4; p++) s.addClause(vars[p]);
    for (let h = 0; h < 3; h++)
      for (let p = 0; p < 4; p++) for (let q = p + 1; q < 4; q++) s.addClause([-vars[p][h], -vars[q][h]]);
    expect(s.solve()).toBe(false);
  });
});

describe('stable models', () => {
  it('even/odd loop through negation gives two models', () => {
    const p = predicate('p');
    const q = predicate('q');
    expect(sets([rule(p(), not(q())), rule(q(), not(p()))])).toEqual(['p', 'q']);
  });

  it('positive loops are unfounded', () => {
    const a = predicate('a');
    const b = predicate('b');
    const c = predicate('c');
    expect(sets([rule(a(), b()), rule(b(), a())])).toEqual(['']);
    expect(sets([rule(a(), b()), rule(b(), a()), rule(a(), not(c())), rule(c(), not(a()))])).toEqual(['a b', 'c']);
  });

  it('choice rules and constraints', () => {
    const a = predicate('a');
    const b = predicate('b');
    expect(sets([choice([a(), b()])])).toEqual(['', 'a', 'a b', 'b']);
    expect(sets([choice([a(), b()], { exact: 1 })])).toEqual(['a', 'b']);
    expect(sets([choice([a()]), rule(b(), a()), forbid(not(b()))])).toEqual(['a b']);
    expect(sets([choice([a()]), forbid(a()), forbid(not(a()))])).toEqual([]);
  });

  it('facts and integrity constraints', () => {
    const p = predicate('p');
    const q = predicate('q');
    const r = predicate('r');
    const res = answerSets([fact(p()), rule(q(), p()), forbid(q(), not(r()))]);
    expect(res.satisfiable).toBe(false);
    expect(res.exhausted).toBe(true);
  });

  it('#count aggregates including single, multi-element, bounds, and default negation', () => {
    const p = predicate('p', t.int);
    const q = predicate('q', t.int);
    const ok = predicate('ok');
    const [X, Y] = v.ints('X', 'Y');

    expect(sets([choice([p(range(1, 4))]), forbid(count(X, p(X)).neq(2))])).toHaveLength(6);
    expect(sets([choice([p(range(1, 3))]), rule(ok(), count(X, p(X)).gte(2)), forbid(not(ok()))])).toHaveLength(4);
    expect(sets([choice([p(range(1, 3))]), forbid(not(count(X, p(X)).eq(1)))])).toEqual(['p(1)', 'p(2)', 'p(3)']);
    expect(sets([choice([p(range(1, 3))]), forbid(not(count(X, p(X)).between(1, 2)))])).toHaveLength(6);
    expect(sets([choice([p(range(1, 3))]), forbid(count(X, p(X)).lt(2)), forbid(count(X, p(X)).lte(2))])).toEqual([
      'p(1) p(2) p(3)',
    ]);

    // Multi-element `#count` deduplicates matching ground tuples across elements.
    const multi = answerSets([
      facts(p(1), p(2)),
      facts(q(2), q(3)),
      rule(ok(), countElements([elem(X, p(X)), elem(Y, q(Y))]).eq(3)),
    ]);
    expect(multi.models[0].has(ok)).toBe(true);
  });

  it('3-colouring of a triangle has 6 typed models', () => {
    const Color = t.sym('r', 'g', 'b');
    const node = predicate('node', t.int);
    const color = predicate('color', Color);
    const edge = predicate('edge', t.int, t.int);
    const col = predicate('col', t.int, Color);

    const [N, X, Y] = v.ints('N', 'X', 'Y');
    const C = v(Color, 'C');

    const res = answerSets(
      {
        rules: [
          fact(node(range(1, 3))),
          facts(edge, [
            [1, 2],
            [2, 3],
            [1, 3],
          ]),
          fact(color(Color.pool())),
          choice([given(col(N, C), color(C))], { exact: 1 }).when(node(N)),
          forbid(edge(X, Y), col(X, C), col(Y, C)),
        ],
        show: [col],
      },
      { models: 0 },
    );

    expect(res.models).toHaveLength(6);
    for (const m of res.models) {
      const assignment = m.get(col);
      expect(assignment).toHaveLength(3);
      expect(assignment.map(([id]) => id)).toEqual([1, 2, 3]);
      expect(new Set(assignment.map(([, c]) => c)).size).toBe(3);
      expect(m.has(col, 1, assignment[0][1])).toBe(true);
    }
  });

  it('parameterised n-queens counts and numeric tuple ordering', () => {
    const row = predicate('row', t.int);
    const col = predicate('col', t.int);
    const queen = predicate('queen', t.int, t.int);
    const [R, C, R1, R2, C1, C2] = v.ints('R', 'C', 'R1', 'R2', 'C1', 'C2');

    const queensProgram = (n: number) =>
      program({
        rules: [
          fact(row(range(1, n))),
          fact(col(range(1, n))),
          choice([given(queen(R, C), col(C))], { exact: 1 }).when(row(R)),
          forbid(queen(R1, C), queen(R2, C), lt(R1, R2)),
          forbid(queen(R1, C1), queen(R2, C2), lt(R1, R2), eq(abs(sub(R1, R2)), abs(sub(C1, C2)))),
        ],
        show: [queen],
      });

    expect(sets(queensProgram(5))).toHaveLength(10);
    expect(sets(queensProgram(6))).toHaveLength(4);
    const q8 = answerSets(queensProgram(8), { models: 0 });
    expect(q8.models).toHaveLength(92);

    // Numeric Clingo ordering on `model.get`: row 10 comes after row 9, not between 1 and 2.
    const q10 = answerSets(queensProgram(10), { models: 1 });
    expect(q10.models[0].get(queen).map(([r]) => r)).toEqual([1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
  });

  it('reachability with chosen edges needs loop formulas', () => {
    const node = predicate('node', t.int);
    const edge = predicate('edge', t.int, t.int);
    const reach = predicate('reach', t.int, t.int);
    const [X, Y, Z] = v.ints('X', 'Y', 'Z');

    const r = answerSets(
      {
        rules: [
          fact(node(range(1, 3))),
          choice([edge(X, Y)]).when(node(X), node(Y), neq(X, Y)),
          rule(reach(X, Y), edge(X, Y)),
          rule(reach(X, Z), reach(X, Y), edge(Y, Z)),
          forbid(node(X), node(Y), neq(X, Y), not(reach(X, Y))),
          forbid(count([X, Y], edge(X, Y)).gt(3)),
        ],
        show: [edge],
      },
      { models: 0 },
    );

    expect(r.models.map((m) => m.toString()).sort()).toEqual([
      'edge(1,2) edge(2,3) edge(3,1)',
      'edge(1,3) edge(2,1) edge(3,2)',
    ]);
    expect(r.stats.loopFormulas).toBeGreaterThan(0);
  });

  it('hamiltonian cycle on a small graph', () => {
    const node = predicate('node', t.int);
    const edge = predicate('edge', t.int, t.int);
    const hc = predicate('hc', t.int, t.int);
    const reached = predicate('reached', t.int);
    const leaves = predicate('leaves', t.int);
    const [X, Y, Z] = v.ints('X', 'Y', 'Z');

    const r = answerSets(
      {
        rules: [
          fact(node(range(1, 4))),
          facts(edge, [
            [1, 2],
            [2, 3],
            [3, 4],
            [4, 1],
            [1, 3],
            [2, 4],
          ]),
          choice([given(hc(X, Y), edge(X, Y))]),
          forbid(hc(X, Y), hc(X, Z), neq(Y, Z)),
          forbid(hc(X, Z), hc(Y, Z), neq(X, Y)),
          fact(reached(1)),
          rule(reached(Y), reached(X), hc(X, Y)),
          forbid(node(X), not(reached(X))),
          rule(leaves(X), hc(X, _)),
          forbid(node(X), not(leaves(X))),
        ],
        show: [hc],
      },
      { models: 0 },
    );

    expect(r.models.map((m) => m.toString())).toEqual(['hc(1,2) hc(2,3) hc(3,4) hc(4,1)']);
    expect(r.models[0].get(hc)).toEqual([
      [1, 2],
      [2, 3],
      [3, 4],
      [4, 1],
    ]);
    expect(r.exhausted).toBe(true);
  });

  it('model API: show filtering, get()/has() on hidden predicates, onModel early stop', () => {
    const a = predicate('a');
    const b = predicate('b');
    const c = predicate('c');

    const r = answerSets(
      {
        rules: [fact(a()), rule(b(), a()), choice([c()])],
        show: [b],
      },
      { models: 0 },
    );
    expect(r.models.map((m) => m.symbols)).toEqual([['b'], ['b']]);
    expect(r.models[0].has(a)).toBe(true);
    expect(r.models[0].get(a)).toEqual([[]]);
    expect(r.models[0].all.map((x) => x.key)).toContain('a');

    // Empty `show: []` hides every symbol in `symbols` while keeping `get`/`has` functional.
    const hidden = answerSets({ rules: [fact(a())], show: [] });
    expect(hidden.models[0].symbols).toEqual([]);
    expect(hidden.models[0].has(a)).toBe(true);

    const seen: string[] = [];
    const r2 = answerSets([choice([a(), b(), c()])], {
      models: 0,
      onModel: (m) => (seen.push(m.toString()), seen.length < 3),
    });
    expect(seen).toHaveLength(3);
    expect(r2.exhausted).toBe(false);
  });

  it('classical negation, booleans, and strings', () => {
    const p = predicate('p');
    const q = predicate('q');
    const r = predicate('r', t.str);
    const flag = predicate('flag', t.bool);

    const res = answerSets([fact(p.neg()), rule(q(), p.neg()), fact(r('hi there')), fact(flag(true))]);
    const m = res.models[0];
    expect(m.toString()).toBe('-p flag(true) q r("hi there")');
    expect(m.has(p.neg)).toBe(true);
    expect(m.has(p)).toBe(false);
    expect(m.get(r)).toEqual([['hi there']]);
    expect(m.get(flag)).toEqual([[true]]);
  });

  it('models limit defaults to 1', () => {
    const a = predicate('a');
    const b = predicate('b');
    expect(answerSets([choice([a(), b()])]).models).toHaveLength(1);
  });
});

describe('compile-time type safety', () => {
  it('enforces predicate arity, argument sorts, arithmetic sorts, comparisons, and Model types', () => {
    const Color = t.sym('r', 'g', 'b');
    type ColorType = Infer<typeof Color>;
    expectTypeOf<ColorType>().toEqualTypeOf<'r' | 'g' | 'b'>();

    const p0 = predicate('p0');
    const edge = predicate('edge', t.int, t.int);
    const col = predicate('col', t.int, Color);
    const label = predicate('label', t.int, t.str);

    const X = v.int('X');
    const S = v.str('S');
    const C = v(Color, 'C');

    // Valid calls compile cleanly.
    p0();
    edge(1, 2);
    edge(X, _);
    col(X, 'r');
    col(1, C);
    lt(X, 10);
    lt(0, X);
    eq(C, 'b');
    eq('g', C);
    gte(X, lte(X, 5) ? 1 : 0);

    // Arity mismatches are compile errors.
    // @ts-expect-error p0 takes 0 arguments
    const _badArity0 = () => p0(1);
    // @ts-expect-error edge takes 2 arguments
    const _badArity1 = () => edge(1);
    // @ts-expect-error edge takes 2 arguments
    const _badArity3 = () => edge(1, 2, 3);

    // Argument sort mismatches are compile errors.
    // @ts-expect-error 'yellow' is not in 'r' | 'g' | 'b'
    const _badEnum = () => col(1, 'yellow');
    // @ts-expect-error swapped (Color, int) instead of (int, Color)
    const _badSwap = () => col('r', 1);
    // @ts-expect-error Color variable passed to int slot
    const _badVarSlot = () => edge(X, C);
    // @ts-expect-error general string variable passed to finite Color enum slot
    const _badStrToEnum = () => col(X, S);
    // @ts-expect-error number passed to string slot
    const _badNumToStr = () => label(1, 42);

    // Arithmetic and ranges accept integers only (and reject `_` wildcards).
    // @ts-expect-error cannot add Color variable
    const _badAdd = () => add(C, 1);
    // @ts-expect-error cannot use string in range
    const _badRange = () => range(1, S);
    // @ts-expect-error wildcard not allowed in arithmetic
    const _badWildcardArith = () => add(X, _);

    // Cross-sort comparisons and invalid enum comparisons are compile errors (NoInfer blocks widening).
    // @ts-expect-error cannot compare int variable with Color variable
    const _badCmpVars = () => lt(X, C);
    // @ts-expect-error cannot compare int variable with string variable
    const _badCmpIntStr = () => eq(X, S);
    // @ts-expect-error 'yellow' is not in Color
    const _badCmpEnum = () => eq(C, 'yellow');
    // @ts-expect-error wildcard not allowed in comparison
    const _badCmpWildcard = () => eq(X, _);

    // Structural ASP restrictions enforced by types.
    // @ts-expect-error double default negation `not not` is disallowed
    const _badNotNot = () => not(not(p0()));
    // @ts-expect-error `not` cannot wrap a comparison literal
    const _badNotCmp = () => not(lt(X, 5));
    // @ts-expect-error rule head cannot be default-negated
    const _badNegHead = () => rule(not(p0()));
    // @ts-expect-error fact cannot be default-negated
    const _badNegFact = () => fact(not(p0()));
    // @ts-expect-error aggregates are not allowed inside choice element conditions
    const _badAggInCond = () => given(p0(), count(X, edge(X, 1)).gt(0));
    // @ts-expect-error double classical negation `--p` does not exist on `.neg`
    const _badDoubleClassicalNeg = () => p0.neg.neg;

    // Model query return types and argument checking.
    const res = answerSets([fact(col(1, 'r')), fact(p0())]);
    const model = res.models[0];
    const rows = model.get(col);
    expectTypeOf(rows).toEqualTypeOf<[number, 'r' | 'g' | 'b'][]>();
    expectTypeOf(model.get(p0)).toEqualTypeOf<[][]>();
    expectTypeOf(model.has(col, 1, 'r')).toEqualTypeOf<boolean>();

    // @ts-expect-error string keys are not accepted by model.has
    const _badHasString = () => model.has('col(1,r)');
    // @ts-expect-error wrong arity in model.has
    const _badHasArity = () => model.has(col, 1);
    // @ts-expect-error invalid enum value in model.has
    const _badHasSort = () => model.has(col, 1, 'yellow');

    expect([
      _badArity0,
      _badArity1,
      _badArity3,
      _badEnum,
      _badSwap,
      _badVarSlot,
      _badStrToEnum,
      _badNumToStr,
      _badAdd,
      _badRange,
      _badWildcardArith,
      _badCmpVars,
      _badCmpIntStr,
      _badCmpEnum,
      _badCmpWildcard,
      _badNotNot,
      _badNotCmp,
      _badNegHead,
      _badNegFact,
      _badAggInCond,
      _badDoubleClassicalNeg,
      _badHasString,
      _badHasArity,
      _badHasSort,
    ]).toHaveLength(24);
  });
});
