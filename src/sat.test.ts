import { describe, it, expect } from 'vitest';
import { SatSolver } from './sat.js';

function makeVars(sat: SatSolver, n: number): number[] {
  return Array.from({ length: n }, () => sat.newVar());
}

function modelSatisfies(sat: SatSolver, clauses: number[][]): boolean {
  return clauses.every((c) => c.some((l) => (l > 0 ? sat.value(l) : !sat.value(-l))));
}

describe('SatSolver', () => {
  it('numbers variables from 1 and tracks numVars', () => {
    const sat = new SatSolver();
    expect(sat.numVars).toBe(0);
    expect(sat.newVar()).toBe(1);
    expect(sat.newVar()).toBe(2);
    expect(sat.numVars).toBe(2);
  });

  it('solves an empty formula as satisfiable', () => {
    const sat = new SatSolver();
    expect(sat.solve()).toBe(true);
    expect(sat.satisfiable).toBe(true);
  });

  it('honours unit clauses in the model', () => {
    const sat = new SatSolver();
    const [a, b] = makeVars(sat, 2);
    sat.addClause([a]);
    sat.addClause([-b]);
    expect(sat.solve()).toBe(true);
    expect(sat.value(a)).toBe(true);
    expect(sat.value(b)).toBe(false);
  });

  it('finds a model that satisfies every clause', () => {
    const sat = new SatSolver();
    const [a, b, c, d] = makeVars(sat, 4);
    const clauses = [[a, b], [-a, c], [-b, -c], [-c, d], [-d, -a, b]];
    for (const cl of clauses) expect(sat.addClause(cl)).toBe(true);
    expect(sat.solve()).toBe(true);
    expect(modelSatisfies(sat, clauses)).toBe(true);
  });

  it('reports conflicting unit clauses as unsatisfiable and stays that way', () => {
    const sat = new SatSolver();
    const [a] = makeVars(sat, 1);
    expect(sat.addClause([a])).toBe(true);
    expect(sat.addClause([-a])).toBe(false);
    expect(sat.satisfiable).toBe(false);
    expect(sat.solve()).toBe(false);
    expect(sat.addClause([a])).toBe(false);
  });

  it('treats an empty clause as unsatisfiable', () => {
    const sat = new SatSolver();
    makeVars(sat, 1);
    expect(sat.addClause([])).toBe(false);
    expect(sat.solve()).toBe(false);
  });

  it('ignores tautologies and duplicate literals', () => {
    const sat = new SatSolver();
    const [a, b] = makeVars(sat, 2);
    expect(sat.addClause([a, -a])).toBe(true);
    expect(sat.addClause([b, b])).toBe(true);
    expect(sat.solve()).toBe(true);
    expect(sat.value(b)).toBe(true);
  });

  it('proves the pigeonhole principle PHP(3,2) unsatisfiable via learning', () => {
    const sat = new SatSolver();
    // p[i][j]: pigeon i in hole j
    const p = [0, 1, 2].map(() => makeVars(sat, 2));
    for (const row of p) sat.addClause(row);
    for (let j = 0; j < 2; j++) {
      for (let i = 0; i < 3; i++) {
        for (let k = i + 1; k < 3; k++) sat.addClause([-p[i][j], -p[k][j]]);
      }
    }
    expect(sat.solve()).toBe(false);
    expect(sat.satisfiable).toBe(false);
  });

  it('solves a satisfiable pigeonhole instance PHP(4,4) with a valid assignment', () => {
    const sat = new SatSolver();
    const n = 4;
    const p = Array.from({ length: n }, () => makeVars(sat, n));
    const clauses: number[][] = [];
    for (const row of p) clauses.push([...row]);
    for (let j = 0; j < n; j++) {
      for (let i = 0; i < n; i++) {
        for (let k = i + 1; k < n; k++) clauses.push([-p[i][j], -p[k][j]]);
      }
    }
    for (const c of clauses) sat.addClause(c);
    expect(sat.solve()).toBe(true);
    expect(modelSatisfies(sat, clauses)).toBe(true);
  });

  it('supports incremental clauses between solve() calls (model enumeration)', () => {
    const sat = new SatSolver();
    const [a, b] = makeVars(sat, 2);
    sat.addClause([a, b]);
    const models = new Set<string>();
    while (sat.solve()) {
      const va = sat.value(a);
      const vb = sat.value(b);
      models.add(`${va}${vb}`);
      // blocking clause
      sat.addClause([va ? -a : a, vb ? -b : b]);
    }
    expect([...models].sort()).toEqual(['falsetrue', 'truefalse', 'truetrue']);
    expect(sat.satisfiable).toBe(false);
  });

  it('becomes unsatisfiable when a later clause contradicts propagated units', () => {
    const sat = new SatSolver();
    const [a, b] = makeVars(sat, 2);
    sat.addClause([-a, b]);
    sat.addClause([a]);
    expect(sat.addClause([-b])).toBe(false);
    expect(sat.solve()).toBe(false);
  });

  it('records search statistics on non-trivial instances', () => {
    const sat = new SatSolver();
    const p = [0, 1, 2, 3].map(() => makeVars(sat, 3));
    for (const row of p) sat.addClause(row);
    for (let j = 0; j < 3; j++) {
      for (let i = 0; i < 4; i++) {
        for (let k = i + 1; k < 4; k++) sat.addClause([-p[i][j], -p[k][j]]);
      }
    }
    expect(sat.solve()).toBe(false);
    expect(sat.stats.conflicts).toBeGreaterThan(0);
    expect(sat.stats.decisions).toBeGreaterThan(0);
    expect(sat.stats.propagations).toBeGreaterThan(0);
  });

  it('handles many variables (growth beyond initial buffers)', () => {
    const sat = new SatSolver();
    const vars = makeVars(sat, 200);
    const clauses: number[][] = [];
    for (let i = 0; i + 1 < vars.length; i++) clauses.push([-vars[i], vars[i + 1]]);
    clauses.push([vars[0]]);
    for (const c of clauses) sat.addClause(c);
    expect(sat.solve()).toBe(true);
    expect(vars.every((v) => sat.value(v))).toBe(true);
  });
});
