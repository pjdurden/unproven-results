# If P = PSPACE, every polynomial-space problem is decided by one machine that is fast and small at the same time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [087-if-p-pspace-every-polynomial-space-problem-is-decided-by-one-try2.lean](087-if-p-pspace-every-polynomial-space-problem-is-decided-by-one-try2.lean)

## Result
Assume every decision problem solvable in polynomial space is also solvable in polynomial time. Then every polynomial-space problem `f` has a single finite TM2 machine `M` and a polynomial `q` such that, on every input `a`:

- `M` decides `f` within its polynomial time bound `T`.
- No configuration of `M`'s run appears after step `T(|a|)`, so the run has at most `T(|a|) + 1` configurations.
- Every configuration on the run uses at most `q(|a|)` stack cells.

So the problem has one algorithm that is polynomial in time and in space at once, and both bounds hold for that same machine.

## How it follows from the hypothesis
1. **A fast machine.** Apply the hypothesis to `f`. This gives a polynomial-time machine `P` with time polynomial `T`. On input `a`, its run from `initList a` reaches the halting configuration `haltList [f a]` after `s ≤ T(|a|)` steps.
2. **Nothing happens after halting (`iter_none`, `le_of_halt`).** Once iterating `flip bind step` reaches `none`, it stays at `none`. The halting configuration has label `none`, so its step is `none`. So if the run gives `some c` at step `n`, then `n ≤ s ≤ T(|a|)`.
3. **Pushes per statement (`pushCount`, `sum_update_le`, `stepAux_size`).** Count the `push` operations in a statement, taking the larger count at each branch. Induction on the statement shows that `stepAux` adds at most that many cells to the total stack length. Each `push` adds one cell, each `pop` removes at most one, and the other operations leave the stacks unchanged.
4. **Growth per step (`machC`, `step_size`).** Let `C` be the sum of these counts over the machine's finitely many labels. Then one step increases `cfgSize` by at most `C`.
5. **Size at the start (`initList_stk_len`, `cfgSize_initList`).** Only the input stack is nonempty at the start, so the starting configuration has `cfgSize` equal to the input length.
6. **Space along the run (`iter_size`).** By induction on `n`, every configuration reached at step `n` has `cfgSize ≤ |a| + n·C`.
7. **Combining the bounds (`main`).** Step 2 gives `n ≤ T(|a|)`, so every configuration on the run has size at most `|a| + T(|a|)·C`. This is the polynomial `q = X + T·C(C)` evaluated at `|a|`.

## Why the hypothesis is needed
The Result implies the Hypothesis (`reverse`): drop the space bound and the run-length bound, and what is left is a polynomial-time machine for `f`. Proving the Result without the hypothesis would therefore settle P = PSPACE, which is open. The hypothesis provides the polynomial-time machine. Steps 2 to 6 then prove, inside Mathlib's TM2 model, that a time bound gives a space bound.

```lean
/-- `f` is decided by a single polynomial-time TM2 machine whose run, on every input, contains
no configuration past its time bound and never uses more than polynomially many stack cells. -/
def InPTimeAndSpace (f : List Bool → Bool) : Prop :=
  ∃ (P : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f)
    (q : Polynomial ℕ),
    ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg P.tm.Γ P.tm.Λ P.tm.σ),
      (flip bind (Turing.TM2.step P.tm.m))^[n]
          (some (Turing.initList P.tm (a.map P.inputAlphabet.invFun))) = some c →
        n ≤ P.time.eval a.length ∧ cfgSize P.tm c ≤ q.eval a.length

/-- Every polynomial-space decision problem is decided by one machine that is simultaneously
polynomial-time and polynomial-space. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InPTimeAndSpace f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English summary matches the Lean `Result`. It promises one machine that has the hypothesis's time polynomial T, has no configuration after step T(|a|), and keeps every configuration within q(|a|) stack cells. It claims nothing beyond that.

The result does not rest on the wild part of the hypothesis. The hypothesis is used once, to get a polynomial-time machine for f. Everything after that is the standard fact DTIME(t) ⊆ DSPACE(t): a machine that runs for t steps uses at most about |input| + C·t cells, because each step pushes at most a constant number of cells. Steps 2–7 of the proof just formalize that fact in Mathlib's TM2 model.

The proof's own `reverse` lemma shows the Result implies the Hypothesis. So, given the known fact "polynomial time on a machine gives polynomial space on the same machine," the Result says the same thing as P = PSPACE. It adds no new consequence of the wild assumption; it only restates it with the textbook time-to-space bound attached. The Lean work on space accounting is real, but the mathematical content is known.

Search: "DTIME(t) subset DSPACE(t) time bound implies space bound P subset PSPACE". Course notes treat DTIME(f) ⊆ DSPACE(f) as an easy standard observation and derive P ⊆ PSPACE from it.

Sources:
- [Oxford, Goldberg, Computational Complexity slides 3](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/slides3.pdf)
- [Oxford, Goldberg, Computational Complexity slides 7](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/2021-22/slides7.pdf)
- [UMass, Immerman, lecture 5](https://people.cs.umass.edu/~immerman/cs601/lect5.pdf)
- [Buffalo, Regan, complexity class inclusions](https://cse.buffalo.edu/faculty/regan/cse491596/CSE596inclusions.pdf)
- [UMD, Gasarch, time classes notes](https://cs.umd.edu/~gasarch/COURSES/452/S25/notes/timeclasses.pdf)
