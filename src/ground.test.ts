import { describe, expect, it } from 'vitest';
import { add, choice, count, eq, facts, forbid, given, lt, not, predicate, range, rule, v } from './build.js';
import { intCodec } from './codec.js';
import { GroundError, ground, groundToString, isGLit, type GBodyItem, type GCount } from './ground.js';

const edge = predicate('edge', intCodec, intCodec);
const reach = predicate('reach', intCodec, intCodec);
const node = predicate('node', intCodec);
const p = predicate('p', intCodec);
const q = predicate('q');
const r = predicate('r');

const keys = (gp: ReturnType<typeof ground>) => gp.atoms.map((a) => a.key).sort();

describe('ground', () => {
  it('computes the transitive closure fixpoint and assigns sequential ids', () => {
    const [X, Y, Z] = v.ints('X', 'Y', 'Z');
    const gp = ground([
      facts(edge, [
        [1, 2],
        [2, 3],
      ]),
      rule(reach(X, Y), edge(X, Y)),
      rule(reach(X, Z), reach(X, Y), edge(Y, Z)),
    ]);

    expect(keys(gp)).toEqual(['edge(1,2)', 'edge(2,3)', 'reach(1,2)', 'reach(1,3)', 'reach(2,3)']);
    gp.atoms.forEach((a, i) => expect(a.id).toBe(i));
    const reach13 = gp.atoms.find((a) => a.key === 'reach(1,3)')!;
    expect(reach13.name).toBe('reach');
    expect(reach13.args).toHaveLength(2);
    expect(gp.shows).toBeNull();
    // Facts are rules with a head and an empty body.
    const facts13 = gp.rules.filter((g) => g.head !== null && g.body.length === 0);
    expect(facts13).toHaveLength(2);
  });

  it('expands ranges in heads and drops duplicate ground rules', () => {
    const gp = ground([rule(node(range(1, 3))), rule(node(range(2, 3)))]);
    expect(keys(gp)).toEqual(['node(1)', 'node(2)', 'node(3)']);
    expect(gp.rules).toHaveLength(3);
  });

  it('copies show signatures from a program spec', () => {
    const gp = ground({ rules: [rule(q())], show: [q] });
    expect(gp.shows).toEqual([{ name: 'q', arity: 0 }]);
  });

  it('evaluates comparisons and arithmetic while grounding', () => {
    const [X, Y] = v.ints('X', 'Y');
    const gp = ground([facts(p, [[1], [2], [3]]), rule(node(X), p(X), lt(X, 3)), rule(p(Y), eq(Y, 7))]);
    expect(keys(gp)).toContain('node(1)');
    expect(keys(gp)).toContain('node(2)');
    expect(keys(gp)).not.toContain('node(3)');
    expect(keys(gp)).toContain('p(7)');
  });

  it('drops negative literals on underivable atoms and discards rules that need them positively', () => {
    const gp = ground([rule(q(), not(r())), rule(p(1), r())]);
    expect(keys(gp)).toEqual(['q']);
    expect(gp.rules).toEqual([{ head: 0, choice: null, body: [] }]);
  });

  it('keeps negative literals on derivable atoms as neg refs', () => {
    const gp = ground([rule(r(), not(q())), rule(q(), not(r()))]);
    expect(keys(gp)).toEqual(['q', 'r']);
    const qId = gp.atoms.find((a) => a.key === 'q')!.id;
    const rId = gp.atoms.find((a) => a.key === 'r')!.id;
    expect(gp.rules).toContainEqual({ head: rId, choice: null, body: [{ atom: qId, neg: true }] });
    expect(gp.rules).toContainEqual({ head: qId, choice: null, body: [{ atom: rId, neg: true }] });
  });

  it('grounds integrity constraints with a null head and null choice', () => {
    const gp = ground([facts(p, [[1]]), forbid(p(1))]);
    const constraint = gp.rules.find((g) => g.head === null)!;
    expect(constraint.choice).toBeNull();
    expect(constraint.body).toEqual([{ atom: gp.atoms.find((a) => a.key === 'p(1)')!.id, neg: false }]);
  });

  it('grounds choice rules with conditions and bounds', () => {
    const X = v.int('X');
    const gp = ground([facts(node, [[1], [2]]), choice([given(p(X), node(X))], { min: 1, max: 2 })]);
    const rule0 = gp.rules.find((g) => g.choice !== null)!;
    expect(rule0.head).toBeNull();
    expect(rule0.choice!.lower).toBe(1);
    expect(rule0.choice!.upper).toBe(2);
    expect(rule0.choice!.elements.map((e) => gp.atoms[e.atom].key)).toEqual(['p(1)', 'p(2)']);
    expect(rule0.choice!.elements.every((e) => e.cond.length === 1 && !e.cond[0].neg)).toBe(true);
    expect(keys(gp)).toContain('p(2)');
  });

  it('grounds #count aggregates into GCount body items distinguishable via isGLit', () => {
    const X = v.int('X');
    const gp = ground([facts(p, [[1], [2]]), rule(q(), count(X, p(X)).gte(2))]);
    const qId = gp.atoms.find((a) => a.key === 'q')!.id;
    const g = gp.rules.find((x) => x.head === qId)!;
    expect(g.body).toHaveLength(1);
    const item: GBodyItem = g.body[0];
    expect(isGLit(item)).toBe(false);
    const agg = item as GCount;
    expect(agg.kind).toBe('count');
    expect(agg.negated).toBe(false);
    expect(agg.lower).toBe(2);
    expect(agg.upper).toBeNull();
    expect(agg.elements.map((e) => e.tuple).sort()).toEqual(['1', '2']);

    const lit: GBodyItem = { atom: 0, neg: false };
    expect(isGLit(lit)).toBe(true);
  });

  it('throws GroundError for unsafe rules naming the variable', () => {
    const X = v.int('X');
    expect(() => ground([rule(p(X))])).toThrow(GroundError);
    expect(() => ground([rule(p(X))])).toThrow(/unsafe rule: variable X/);
    expect(() => ground([rule(q(), not(p(X)))])).toThrow(/unsafe rule/);
  });

  it('rejects range terms inside body atoms', () => {
    expect(() => ground([rule(q(), p(range(1, 2)))])).toThrow(/range and pool terms/);
  });

  it('aborts non-terminating programs once maxAtoms is exceeded', () => {
    const [X, Y] = v.ints('X', 'Y');
    const infinite = [rule(p(0)), rule(p(Y), p(X), eq(Y, add(X, 1)))];
    expect(() => ground(infinite, { maxAtoms: 50 })).toThrow(GroundError);
    expect(() => ground(infinite, { maxAtoms: 50 })).toThrow(/more than 50 ground atoms/);
    // A finite program under the limit is fine.
    expect(() => ground(facts(p, [[1], [2], [3]]), { maxAtoms: 3 })).not.toThrow();
    expect(() => ground(facts(p, [[1], [2], [3]]), { maxAtoms: 2 })).toThrow(GroundError);
  });
});

describe('groundToString', () => {
  it('renders facts, normal rules, constraints and negation', () => {
    const X = v.int('X');
    const gp = ground([facts(p, [[1]]), rule(q(), p(1), not(r())), rule(node(X), p(X)), forbid(p(1), q())]);
    const lines = groundToString(gp).split('\n');
    expect(lines).toContain('p(1).');
    expect(lines).toContain('q :- p(1).');
    expect(lines).toContain('node(1) :- p(1).');
    expect(lines).toContain(':- p(1), q.');
  });

  it('renders choice heads with bounds and conditions', () => {
    const X = v.int('X');
    const gp = ground([facts(node, [[1], [2]]), choice([given(p(X), node(X))], { min: 1, max: 2 })]);
    expect(groundToString(gp)).toContain('1 { p(1) : node(1); p(2) : node(2) } 2.');
  });

  it('renders #count items with bounds', () => {
    const X = v.int('X');
    const gp = ground([facts(p, [[1], [2]]), rule(q(), count(X, p(X)).between(1, 3))]);
    expect(groundToString(gp)).toContain('q :- 1 <= #count{1 : p(1); 2 : p(2)} <= 3.');
  });

  it('returns an empty string for an empty program', () => {
    expect(groundToString(ground([]))).toBe('');
  });
});
