/**
 * Small CDCL SAT solver: two watched literals, 1UIP learning, VSIDS branching,
 * phase saving and Luby restarts. Literals are signed integers (`v` / `-v`, v ≥ 1).
 * Clauses can be added between `solve()` calls, which is how the ASP layer adds
 * loop formulas and blocking clauses incrementally.
 */
export class SatSolver {
  numVars = 0;
  readonly stats = { conflicts: 0, decisions: 0, propagations: 0, learnt: 0 };

  private clauses: number[][] = [];
  /** watches[code] = clauses in which literal `code` is one of the two watched literals. */
  private watches: number[][] = [[], []];
  private assigns: Int8Array = new Int8Array(1);
  private levels: Int32Array = new Int32Array(1);
  private reasons: Int32Array = new Int32Array(1);
  private activity: Float64Array = new Float64Array(1);
  private phase: Int8Array = new Int8Array(1);
  private seen: Uint8Array = new Uint8Array(1);
  private heap: number[] = [];
  private heapPos: Int32Array = new Int32Array(1);
  private trail: number[] = [];
  private trailLim: number[] = [];
  private qhead = 0;
  private varInc = 1;
  private ok = true;

  // ------------------------------------------------------------ public API

  newVar(): number {
    const v = ++this.numVars;
    if (v >= this.assigns.length) this.grow();
    this.phase[v] = -1;
    this.watches.push([], []);
    this.heapInsert(v);
    return v;
  }

  /** Current value of a variable in the last model: true / false. */
  value(v: number): boolean {
    return this.assigns[v] === 1;
  }

  get satisfiable(): boolean {
    return this.ok;
  }

  /** Add a clause (at decision level 0). Returns false if the formula became unsatisfiable. */
  addClause(lits: number[]): boolean {
    if (!this.ok) return false;
    this.cancelUntil(0);
    const sorted = [...new Set(lits)].sort((a, b) => Math.abs(a) - Math.abs(b) || a - b);
    const clause: number[] = [];
    for (let i = 0; i < sorted.length; i++) {
      const l = sorted[i];
      if (i + 1 < sorted.length && sorted[i + 1] === -l) return true; // tautology
      const val = this.litValue(this.code(l));
      if (val === 1) return true;
      if (val === 0) clause.push(this.code(l));
    }
    if (clause.length === 0) {
      this.ok = false;
      return false;
    }
    if (clause.length === 1) {
      this.enqueue(clause[0], -1);
      this.ok = this.propagate() === -1;
      return this.ok;
    }
    const idx = this.clauses.push(clause) - 1;
    this.watches[clause[0]].push(idx);
    this.watches[clause[1]].push(idx);
    return true;
  }

  /** Search for a model. The assignment stays in place until the next `addClause`/`solve`. */
  solve(): boolean {
    if (!this.ok) return false;
    this.cancelUntil(0);
    if (this.propagate() !== -1) {
      this.ok = false;
      return false;
    }
    let restarts = 0;
    for (;;) {
      const result = this.search(100 * luby(restarts++));
      if (result !== undefined) return result;
    }
  }

  // ------------------------------------------------------------ private helpers

  private grow(): void {
    const n = Math.max(16, this.assigns.length * 2);
    const copy = <T extends Int8Array | Int32Array | Float64Array | Uint8Array>(old: T, make: (n: number) => T): T => {
      const next = make(n);
      next.set(old);
      return next;
    };
    this.assigns = copy(this.assigns, (k) => new Int8Array(k));
    this.levels = copy(this.levels, (k) => new Int32Array(k));
    this.reasons = copy(this.reasons, (k) => new Int32Array(k));
    this.activity = copy(this.activity, (k) => new Float64Array(k));
    this.phase = copy(this.phase, (k) => new Int8Array(k));
    this.seen = copy(this.seen, (k) => new Uint8Array(k));
    this.heapPos = copy(this.heapPos, (k) => new Int32Array(k).fill(-1));
  }

  private code(lit: number): number {
    return lit > 0 ? lit * 2 : -lit * 2 + 1;
  }
  private litValue(code: number): number {
    const a = this.assigns[code >> 1];
    return code & 1 ? -a : a;
  }
  private get decisionLevel(): number {
    return this.trailLim.length;
  }

  private enqueue(code: number, reason: number): void {
    const v = code >> 1;
    this.assigns[v] = code & 1 ? -1 : 1;
    this.levels[v] = this.decisionLevel;
    this.reasons[v] = reason;
    this.trail.push(code);
  }

  /** Returns the index of a conflicting clause, or -1. */
  private propagate(): number {
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      this.stats.propagations++;
      const falseLit = p ^ 1;
      const ws = this.watches[falseLit];
      let i = 0;
      let j = 0;
      while (i < ws.length) {
        const ci = ws[i++];
        const c = this.clauses[ci];
        if (c[0] === falseLit) {
          c[0] = c[1];
          c[1] = falseLit;
        }
        if (this.litValue(c[0]) === 1) {
          ws[j++] = ci;
          continue;
        }
        let found = false;
        for (let k = 2; k < c.length; k++) {
          if (this.litValue(c[k]) !== -1) {
            c[1] = c[k];
            c[k] = falseLit;
            this.watches[c[1]].push(ci);
            found = true;
            break;
          }
        }
        if (found) continue;
        ws[j++] = ci;
        if (this.litValue(c[0]) === -1) {
          while (i < ws.length) ws[j++] = ws[i++];
          ws.length = j;
          this.qhead = this.trail.length;
          return ci;
        }
        this.enqueue(c[0], ci);
      }
      ws.length = j;
    }
    return -1;
  }

  private analyze(confl: number): { learnt: number[]; backtrackLevel: number } {
    const learnt: number[] = [0];
    let pathC = 0;
    let p = -1;
    let index = this.trail.length - 1;
    do {
      const c = this.clauses[confl];
      for (let k = 0; k < c.length; k++) {
        const q = c[k];
        const v = q >> 1;
        if (p !== -1 && v === p >> 1) continue;
        if (!this.seen[v] && this.levels[v] > 0) {
          this.seen[v] = 1;
          this.bump(v);
          if (this.levels[v] >= this.decisionLevel) pathC++;
          else learnt.push(q);
        }
      }
      while (!this.seen[this.trail[index] >> 1]) index--;
      p = this.trail[index--];
      confl = this.reasons[p >> 1];
      this.seen[p >> 1] = 0;
      pathC--;
    } while (pathC > 0);
    learnt[0] = p ^ 1;

    let backtrackLevel = 0;
    if (learnt.length > 1) {
      let maxI = 1;
      for (let i = 2; i < learnt.length; i++) if (this.levels[learnt[i] >> 1] > this.levels[learnt[maxI] >> 1]) maxI = i;
      const tmp = learnt[1];
      learnt[1] = learnt[maxI];
      learnt[maxI] = tmp;
      backtrackLevel = this.levels[learnt[1] >> 1];
    }
    for (const l of learnt) this.seen[l >> 1] = 0;
    return { learnt, backtrackLevel };
  }

  private cancelUntil(level: number): void {
    if (this.decisionLevel <= level) return;
    for (let c = this.trail.length - 1; c >= this.trailLim[level]; c--) {
      const code = this.trail[c];
      const v = code >> 1;
      this.phase[v] = this.assigns[v];
      this.assigns[v] = 0;
      this.reasons[v] = -1;
      this.heapInsert(v);
    }
    this.trail.length = this.trailLim[level];
    this.trailLim.length = level;
    this.qhead = this.trail.length;
  }

  private search(conflictLimit: number): boolean | undefined {
    let conflicts = 0;
    for (;;) {
      const confl = this.propagate();
      if (confl !== -1) {
        this.stats.conflicts++;
        conflicts++;
        if (this.decisionLevel === 0) {
          this.ok = false;
          return false;
        }
        const { learnt, backtrackLevel } = this.analyze(confl);
        this.cancelUntil(backtrackLevel);
        if (learnt.length === 1) {
          this.enqueue(learnt[0], -1);
        } else {
          const idx = this.clauses.push(learnt) - 1;
          this.stats.learnt++;
          this.watches[learnt[0]].push(idx);
          this.watches[learnt[1]].push(idx);
          this.enqueue(learnt[0], idx);
        }
        this.varInc *= 1 / 0.95;
      } else {
        if (conflicts >= conflictLimit) {
          this.cancelUntil(0);
          return undefined;
        }
        const v = this.pickBranch();
        if (v === 0) return true;
        this.stats.decisions++;
        this.trailLim.push(this.trail.length);
        this.enqueue(this.phase[v] > 0 ? v * 2 : v * 2 + 1, -1);
      }
    }
  }

  // ------------------------------------------------------------ VSIDS heap

  private bump(v: number): void {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 1; i <= this.numVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.heapPos[v] >= 0) this.siftUp(this.heapPos[v]);
  }

  private heapInsert(v: number): void {
    if (this.heapPos[v] >= 0) return;
    this.heap.push(v);
    this.heapPos[v] = this.heap.length - 1;
    this.siftUp(this.heap.length - 1);
  }

  private siftUp(i: number): void {
    const heap = this.heap;
    const v = heap[i];
    while (i > 0) {
      const parent = (i - 1) >> 1;
      if (this.activity[heap[parent]] >= this.activity[v]) break;
      heap[i] = heap[parent];
      this.heapPos[heap[i]] = i;
      i = parent;
    }
    heap[i] = v;
    this.heapPos[v] = i;
  }

  private siftDown(i: number): void {
    const heap = this.heap;
    const v = heap[i];
    const n = heap.length;
    for (;;) {
      let child = i * 2 + 1;
      if (child >= n) break;
      if (child + 1 < n && this.activity[heap[child + 1]] > this.activity[heap[child]]) child++;
      if (this.activity[heap[child]] <= this.activity[v]) break;
      heap[i] = heap[child];
      this.heapPos[heap[i]] = i;
      i = child;
    }
    heap[i] = v;
    this.heapPos[v] = i;
  }

  private heapPop(): number {
    const heap = this.heap;
    const top = heap[0];
    const last = heap.pop()!;
    this.heapPos[top] = -1;
    if (heap.length > 0) {
      heap[0] = last;
      this.heapPos[last] = 0;
      this.siftDown(0);
    }
    return top;
  }

  private pickBranch(): number {
    while (this.heap.length > 0) {
      const v = this.heapPop();
      if (this.assigns[v] === 0) return v;
    }
    return 0;
  }
}

/** Luby restart sequence: 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8 … */
function luby(i: number): number {
  let size = 1;
  let seq = 0;
  while (size < i + 1) {
    seq++;
    size = 2 * size + 1;
  }
  let x = i;
  while (size - 1 !== x) {
    size = (size - 1) >> 1;
    seq--;
    x = x % size;
  }
  return Math.pow(2, seq);
}
