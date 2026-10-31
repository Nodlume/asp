import { describe, expect, it } from 'vitest';
import { ground, groundToString } from './ground.js';
import { parse } from './parser.js';
import { answerSets } from './index.js';
import { SatSolver } from './sat.js';
import { compareGround, evalTerm, termToString } from './terms.js';
import type { GroundTerm } from './types.js';

const sets = (src: string, opts: Parameters<typeof answerSets>[1] = {}) =>
  answerSets(src, { models: 0, ...opts }).models.map((m) => m.symbols.join(' ')).sort();

describe('parser', () => {
  it('parses facts, rules, choice rules, aggregates and directives', () => {
    const p = parse(`
      % comment
      #const n = 3.
      node(1..n). edge(1,(2;3)).
      { in(X) : node(X) } = 2.
      reach(X) :- in(X), not out(X), X != 2, #count{ Y : edge(X,Y) } >= 1.
      :- 2 < #count{ X : in(X) }.
      #show in/1.
    `);
    expect(p.rules).toHaveLength(5);
    expect(p.consts.n).toEqual({ kind: 'num', value: 3 });
    expect(p.shows).toEqual([{ name: 'in', arity: 1 }]);
    const choice = p.rules[2].head;
    expect(choice.kind).toBe('choice');
    if (choice.kind === 'choice') {
      expect(choice.elements[0].condition).toHaveLength(1);
      expect(choice.lower).toEqual({ kind: 'num', value: 2 });
      expect(choice.upper).toEqual({ kind: 'num', value: 2 });
    }
    const agg = p.rules[4].body[0];
    expect(agg.kind).toBe('aggregate');
    // `2 < #count{...}` becomes an inclusive lower bound of 2 + 1.
    if (agg.kind === 'aggregate') expect(agg.lower).toEqual({ kind: 'binop', op: '+', left: { kind: 'num', value: 2 }, right: { kind: 'num', value: 1 } });
  });

  it('reports positions on syntax errors', () => {
    expect(() => parse('p(1.\nq.')).toThrow(/line 1/);
    expect(() => parse('#sum{1}.')).toThrow(/unsupported/);
  });

  it('handles classical negation and anonymous variables', () => {
    const p = parse('-p(X) :- q(X, _), not -r(_).');
    expect(p.rules[0].head.kind === 'atom' && p.rules[0].head.atom.name).toBe('-p');
    const body = p.rules[0].body;
    expect(body[1].kind === 'atom' && body[1].atom.name).toBe('-r');
  });
});

describe('terms', () => {
  const n = (v: number): GroundTerm => ({ kind: 'num', value: v });
  const s = (name: string): GroundTerm => ({ kind: 'sym', name });
  it('orders integers before symbols before strings before functions', () => {
    const f: GroundTerm = { kind: 'fn', name: 'f', args: [n(1)] };
    expect(compareGround(n(5), s('a'))).toBeLessThan(0);
    expect(compareGround(s('b'), s('a'))).toBeGreaterThan(0);
    expect(compareGround(s('z'), { kind: 'str', value: 'a' })).toBeLessThan(0);
    expect(compareGround(f, s('zz'))).toBeGreaterThan(0);
    expect(termToString(f)).toBe('f(1)');
  });
  it('evaluates arithmetic', () => {
    const p = parse('x :- X = 7 / 2, Y = 7 \\ 2, Z = 2 ** 3, W = |3 - 10|.');
    const lits = p.rules[0].body;
    const sub = new Map<string, GroundTerm>();
    const vals = lits.map((l) => (l.kind === 'cmp' ? evalTerm(l.right, sub) : null));
    expect(vals.map((v) => v && v.kind === 'num' && v.value)).toEqual([3, 1, 8, 7]);
  });
});

describe('grounder', () => {
  it('expands ranges and joins', () => {
    const gp = ground(parse('p(1..3). q(X,Y) :- p(X), p(Y), X < Y.'));
    const text = groundToString(gp);
    expect(gp.atoms.map((a) => a.key).sort()).toEqual(['p(1)', 'p(2)', 'p(3)', 'q(1,2)', 'q(1,3)', 'q(2,3)']);
    expect(text).toContain('q(1,2) :- p(1), p(2).');
  });

  it('binds variables through assignments and arithmetic', () => {
    const gp = ground(parse('p(1). p(2). r(Y) :- p(X), Y = X * 10. s(X+1) :- p(X).'));
    const keys = gp.atoms.map((a) => a.key);
    expect(keys).toContain('r(20)');
    expect(keys).toContain('s(3)');
  });

  it('drops negative literals on underivable atoms', () => {
    const gp = ground(parse('p :- not q. q :- r.'));
    expect(groundToString(gp)).toBe('p.');
  });

  it('rejects unsafe rules statically', () => {
    expect(() => ground(parse('p(X) :- not q(X).'))).toThrow(/unsafe rule.*X/);
    expect(() => ground(parse('p(X) :- q(Y), X > Y.'))).toThrow(/unsafe/);
    expect(() => ground(parse('p(X) :- q.'))).toThrow(/unsafe/);
    expect(() => ground(parse(':- node(X), not hc(X,_).'))).toThrow(/unsafe rule: variable _/);
    expect(() => ground(parse('{ p(X) : q(Y) }.'))).toThrow(/unsafe/);
    expect(() => ground(parse('c :- #count{ X : q(Y) } > 0.'))).toThrow(/unsafe/);
    // Safe variants.
    expect(() => ground(parse('p(X) :- q(X), not r(X), Y = X + 1, Y > 0.'))).not.toThrow();
    expect(() => ground(parse('c(Y) :- q(Y), #count{ X : r(X, Y) } > 0.'))).not.toThrow();
  });

  it('expands pools in heads and facts', () => {
    const gp = ground(parse('color(r;g;b). p(1,(a;b)).'));
    expect(gp.atoms.map((a) => a.key).sort()).toEqual(['color(b)', 'color(g)', 'color(r)', 'p(1,a)', 'p(1,b)']);
  });

  it('applies #const overrides', () => {
    const gp = ground(parse('#const n = 2. p(1..n).'), { consts: { n: 4 } });
    expect(gp.atoms).toHaveLength(4);
  });

  it('guards against infinite programs', () => {
    expect(() => ground(parse('p(1). p(X+1) :- p(X).'), { maxAtoms: 100 })).toThrow(/100 ground atoms/);
  });

  it('grounds choice conditions and aggregates with local variables', () => {
    const gp = ground(parse('n(1..3). { in(X) : n(X) }. c :- #count{ X : in(X) } = 2.'));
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
    const v: number[][] = [];
    for (let p = 0; p < 4; p++) {
      v.push([]);
      for (let h = 0; h < 3; h++) v[p].push(s.newVar());
    }
    for (let p = 0; p < 4; p++) s.addClause(v[p]);
    for (let h = 0; h < 3; h++)
      for (let p = 0; p < 4; p++) for (let q = p + 1; q < 4; q++) s.addClause([-v[p][h], -v[q][h]]);
    expect(s.solve()).toBe(false);
  });
});

describe('stable models', () => {
  it('even/odd loop through negation gives two models', () => {
    expect(sets('p :- not q. q :- not p.')).toEqual(['p', 'q']);
  });

  it('positive loops are unfounded', () => {
    expect(sets('a :- b. b :- a.')).toEqual(['']);
    expect(sets('a :- b. b :- a. a :- not c. c :- not a.')).toEqual(['a b', 'c']);
  });

  it('choice rules and constraints', () => {
    expect(sets('{ a; b }.')).toEqual(['', 'a', 'a b', 'b']);
    expect(sets('{ a; b } = 1.')).toEqual(['a', 'b']);
    expect(sets('{ a }. b :- a. :- not b.')).toEqual(['a b']);
    expect(sets('{ a }. :- a. :- not a.')).toEqual([]);
  });

  it('facts and integrity constraints', () => {
    const r = answerSets('p. q :- p. :- q, not r.');
    expect(r.satisfiable).toBe(false);
    expect(r.exhausted).toBe(true);
  });

  it('#count aggregates', () => {
    expect(sets('{ p(1..4) }. :- #count{ X : p(X) } != 2.', {}).length).toBe(6);
    expect(sets('{ p(1..3) }. ok :- #count{ X : p(X) } >= 2. :- not ok.').length).toBe(4);
    expect(sets('{ p(1..3) }. :- not #count{ X : p(X) } = 1.')).toEqual(['p(1)', 'p(2)', 'p(3)']);
  });

  it('3-colouring of a triangle has 6 models', () => {
    const src = `
      node(1..3). edge(1,2). edge(2,3). edge(1,3). color(r;g;b).
      1 { col(N,C) : color(C) } 1 :- node(N).
      :- edge(X,Y), col(X,C), col(Y,C).
      #show col/2.
    `;
    const models = sets(src);
    expect(models).toHaveLength(6);
    for (const m of models) expect(m.split(' ')).toHaveLength(3);
  });

  it('n-queens counts', () => {
    const src = `
      #const n = 5.
      row(1..n). col(1..n).
      1 { queen(R,C) : col(C) } 1 :- row(R).
      :- queen(R1,C), queen(R2,C), R1 < R2.
      :- queen(R1,C1), queen(R2,C2), R1 < R2, |R1-R2| = |C1-C2|.
      #show queen/2.
    `;
    expect(sets(src)).toHaveLength(10);
    expect(sets(src, { consts: { n: 6 } })).toHaveLength(4);
    expect(answerSets(src, { consts: { n: 8 }, models: 0 }).models).toHaveLength(92);
  });

  it('reachability with chosen edges needs loop formulas', () => {
    const src = `
      node(1..3).
      { edge(X,Y) } :- node(X), node(Y), X != Y.
      reach(X,Y) :- edge(X,Y).
      reach(X,Z) :- reach(X,Y), edge(Y,Z).
      :- node(X), node(Y), X != Y, not reach(X,Y).
      :- #count{ X,Y : edge(X,Y) } > 3.
      #show edge/2.
    `;
    const r = answerSets(src, { models: 0 });
    // Strongly connected with at most 3 edges on 3 nodes: the two directed 3-cycles.
    expect(r.models.map((m) => m.toString()).sort()).toEqual(['edge(1,2) edge(2,3) edge(3,1)', 'edge(1,3) edge(2,1) edge(3,2)']);
    expect(r.stats.loopFormulas).toBeGreaterThan(0);
  });

  it('hamiltonian cycle on a small graph', () => {
    const src = `
      node(1..4).
      edge(1,2). edge(2,3). edge(3,4). edge(4,1). edge(1,3). edge(2,4).
      { hc(X,Y) : edge(X,Y) }.
      :- hc(X,Y), hc(X,Z), Y != Z.
      :- hc(X,Z), hc(Y,Z), X != Y.
      reached(1).
      reached(Y) :- reached(X), hc(X,Y).
      :- node(X), not reached(X).
      leaves(X) :- hc(X,_).
      :- node(X), not leaves(X).
      #show hc/2.
    `;
    const r = answerSets(src, { models: 0 });
    // 1->3 or 2->4 would give node 4 (or 3) two incoming edges, so only the 4-cycle remains.
    expect(r.models.map((m) => m.toString())).toEqual(['hc(1,2) hc(2,3) hc(3,4) hc(4,1)']);
    expect(r.exhausted).toBe(true);
  });

  it('model API: show filtering, has(), onModel early stop', () => {
    const r = answerSets('a. b :- a. { c }. #show b/0.', { models: 0 });
    expect(r.models.map((m) => m.symbols)).toEqual([['b'], ['b']]);
    expect(r.models[0].has('a')).toBe(true);
    expect(r.models[0].all.map((x) => x.key)).toContain('a');
    const seen: string[] = [];
    const r2 = answerSets('{ a; b; c }.', { models: 0, onModel: (m) => (seen.push(m.toString()), seen.length < 3) });
    expect(seen).toHaveLength(3);
    expect(r2.exhausted).toBe(false);
  });

  it('classical negation and strings', () => {
    expect(sets('-p. q :- -p. r("hi there").')).toEqual(['-p q r("hi there")']);
  });

  it('models limit defaults to 1', () => {
    expect(answerSets('{ a; b }.').models).toHaveLength(1);
  });
});
