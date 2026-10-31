# @quokkaquery/asp

> Built and maintained by [QuokkaQuery](https://quokkaquery.com). Source on [GitHub](https://github.com/Nodlume/asp).

**Answer Set Programming** in TypeScript. Write logic programs in Clingo-style syntax,
ground them, and enumerate their stable models. No native code, no WebAssembly, no runtime
dependencies, so it runs anywhere JavaScript does: browsers, Node, workers, edge functions.

- Parser for the common Clingo fragment: facts, rules, integrity constraints, variables,
  integer arithmetic, ranges `1..n`, pools `p(a;b)`, choice rules with bounds, `#count`
  aggregates, default and classical negation, `#const`, `#show`, strings, tuples.
- Safe-rule grounder with static safety checking and a guard against infinite programs.
- Solver: CDCL SAT core over Clark's completion with lazy loop formulas (the ASSAT
  approach), so non-tight programs (reachability, Hamiltonian cycles, transitive closure
  over chosen edges) are handled correctly. Enumerate one, N, or all models.

## Install

```bash
npm install @quokkaquery/asp
```

## Quick start

```ts
import { answerSets } from '@quokkaquery/asp';

const result = answerSets(`
  #const n = 8.
  row(1..n). col(1..n).
  1 { queen(R,C) : col(C) } 1 :- row(R).
  :- queen(R1,C), queen(R2,C), R1 < R2.
  :- queen(R1,C1), queen(R2,C2), R1 < R2, |R1-R2| = |C1-C2|.
  #show queen/2.
`, { models: 0 });

console.log(result.models.length);        // 92
console.log(result.models[0].symbols);    // ['queen(1,1)', 'queen(2,5)', …]
```

Graph colouring with chosen edges and reachability (a non-tight program):

```ts
const r = answerSets(`
  node(1..3).
  { edge(X,Y) } :- node(X), node(Y), X != Y.
  reach(X,Y) :- edge(X,Y).
  reach(X,Z) :- reach(X,Y), edge(Y,Z).
  :- node(X), node(Y), X != Y, not reach(X,Y).
  :- #count{ X,Y : edge(X,Y) } > 3.
  #show edge/2.
`, { models: 0 });
r.models.map(String); // ['edge(1,2) edge(2,3) edge(3,1)', 'edge(1,3) edge(2,1) edge(3,2)']
```

## Pipeline API

```ts
import { parse, ground, solve, groundToString } from '@quokkaquery/asp';

const program = parse(source);                       // Program AST (throws ParseError with line:col)
const gp = ground(program, { consts: { n: 6 } });    // GroundProgram: atoms + propositional rules
console.log(groundToString(gp));                     // inspect the grounding
const res = solve(gp, { models: 0, onModel: (m) => m.has('queen(1,1)') });
```

`answerSets(source, options)` chains the three. Options: `models` (0 = all, default 1),
`onModel` (return `false` to stop), `consts` (`#const` overrides as numbers or term text),
`maxAtoms` (grounding guard, default 1e6).

Each `Model` has `symbols` (shown atom keys, sorted), `atoms` and `all` (`GroundAtom` objects
with `name`, `args` and `key`), `has(key)` and `toString()`. The `SolveResult` reports
`satisfiable`, `exhausted` (every model enumerated) and `stats` (conflicts, decisions, loop formulas).

## Language

```
% comment            %* block comment *%
#const n = 4.
node(1..n). color(r;g;b).                       % ranges and pools expand in heads
1 { col(N,C) : color(C) } 1 :- node(N).         % choice with bounds and conditions
:- edge(X,Y), col(X,C), col(Y,C).               % integrity constraint
p(X+1) :- p(X), X < 10.                         % arithmetic + - * / \ ** |x|
q(X) :- node(X), not r(X).                      % default negation
-r(X) :- node(X), X > 2.                        % classical negation
ok :- #count{ N : col(N,r) } >= 2.              % aggregate with bound (either side; != allowed)
:- 2 < #count{ N,C : col(N,C), C != r }.
#show col/2.
```

Rules must be **safe**: every variable must occur in a positive body literal (or be assigned
by `V = expr` from bound variables). Grounding throws `GroundError` naming the offending
variables and rule. Anonymous `_` in a negative literal is unsafe, as in Clingo.

Not supported (throws at parse time): `#sum`/`#min`/`#max`, optimisation statements,
disjunctive heads, `not not`, conditional literals outside choice and aggregate elements,
pools inside body literals.

## How it works

1. **Grounding** runs semi-naive bottom-up: each iteration re-instantiates every rule against
   the atoms derived so far, until no new atom appears. Negative literals on atoms that are
   never derivable are dropped.
2. **Encoding**: each atom becomes a SAT variable; each rule body becomes a variable equivalent
   to its conjunction; the completion says an atom is true only if some body supports it.
   Choice elements are supports that do not force the atom; `#count` and choice bounds use a
   unary counter network.
3. **Solving**: a CDCL SAT solver finds a model of the completion. The model is checked for
   unfounded sets; if any exist, loop formulas for the unfounded set and its strongly
   connected components are added and the search continues. A model with no unfounded set
   is a stable model. Blocking clauses enumerate further models.

Programs with tens of thousands of ground rules solve in well under a second (20-queens grounds
and solves in about 0.7 s; a 150-node random 3-colouring in under 0.1 s). For industrial-scale
problems use Clingo itself; this library targets embedding small-to-medium logic programs in
JS applications without a native or WebAssembly dependency.

## License

MIT © [QuokkaQuery](https://quokkaquery.com)

---

Part of the open-source tooling behind [QuokkaQuery](https://quokkaquery.com).
