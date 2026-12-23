# If P = PSPACE, every polynomial-space decision problem has a machine that is fast and small at once

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [087-if-p-pspace-every-polynomial-space-decision-problem-has-a-ma-try1.lean](087-if-p-pspace-every-polynomial-space-decision-problem-has-a-ma-try1.lean)

## Result
Take any decision problem on binary strings that some finite Turing machine (Mathlib's multi-stack TM2 model) decides in polynomial space, with no limit on its running time. Then one machine exists that does both of these:
- it decides the same problem in polynomial time (in Mathlib's `TM2ComputableInPolyTime` sense), and
- every configuration of its run uses at most polynomially many stack cells, measured in the input length.

So any algorithm that uses polynomial space, even one that runs for exponential time, can be replaced by one that is polynomial in both time and space. In complexity terms, PSPACE ⊆ TISP(poly, poly).

## How it follows from the hypothesis
1. `pushes q` is the largest number of `push` instructions on any branch of the statement tree `q`. Lemma `sum_update_le`: if one stack is replaced by a list at most `d` cells longer, the total stack size rises by at most `d`. Lemma `stepAux_size`, by induction on `q`: running `q` raises the total stack size by at most `pushes q`.
2. `stepBound tm` adds up `pushes` over the finitely many labels. Lemma `step_size`: one machine step raises `cfgSize` by at most `stepBound tm`.
3. Lemma `iter_size`: after `n` steps, `cfgSize ≤ cfgSize start + stepBound tm * n`.
4. Lemma `init_size`: the initial configuration has size equal to the input length.
5. Lemmas `iter_none` and `steps_le`: once a machine halts, every later iterate is `none`. So any configuration reached after `n` steps of a machine that halts within `m` steps has `n ≤ m`.
6. `main`: the hypothesis turns the polynomial-space machine into a polynomial-time machine `T` with time bound `time`. By steps 3 to 5, every configuration on `T`'s run has size at most `|a| + stepBound · time(|a|)`, which is the polynomial `X + C(stepBound) · time`.

## Why the hypothesis is needed
Result gives a polynomial-time machine for every PSPACE problem, which is exactly the open inclusion PSPACE ⊆ P. The theorem `reverse` gets Hypothesis back from Result just by dropping the space bound. So Result is equivalent to the wild claim, and no unconditional proof of it is known.

```lean
/-- Every problem decidable in polynomial space is decided by one machine that runs in
polynomial time and whose every reachable configuration uses polynomially many cells. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (T : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) (q : Polynomial ℕ),
      ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg T.tm.Γ T.tm.Λ T.tm.σ),
        (flip bind (Turing.TM2.step T.tm.m))^[n]
            (some (Turing.initList T.tm (a.map T.inputAlphabet.symm))) = some c →
          cfgSize T.tm c ≤ q.eval a.length
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says what Result says and nothing more. It also admits the key point: the theorem `reverse` gets Hypothesis back from Result just by dropping the space bound, so Result is equivalent to Hypothesis.

Result adds only one thing to Hypothesis: a polynomial-time machine also uses polynomial space. That is the standard fact DTIME(t) ⊆ DSPACE(t). Each step adds at most a fixed number of cells, so space is at most input length plus a constant times time. Proof steps 1–5 are just a Lean proof of that fact for Mathlib's TM2 model. Step 6 applies the hypothesis once, directly to the given PSPACE machine.

Mathematically, P ⊆ TISP(poly,poly) holds by that fact alone, so "PSPACE ⊆ TISP(poly,poly)" is just "PSPACE ⊆ P" stated again. The hypothesis does all the work, and Result tells us nothing beyond it. The Lean work on space bounds in the TM2 model may be useful as a library lemma, but as a consequence of P = PSPACE it is not worth keeping.

Search: the space-bounded-by-time fact appears as a "trivial" theorem in standard lecture notes, e.g. [UMass Immerman lect5](https://people.cs.umass.edu/~immerman/cs601/lect5.pdf), [Buffalo Regan inclusions](https://cse.buffalo.edu/faculty/regan/cse491596/CSE596inclusions.pdf), [UMD Gasarch](https://cs.umd.edu/~gasarch/COURSES/452/S25/notes/timeclasses.pdf) and [Oxford Goldberg](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/slides3.pdf). I found no source that states this corollary on its own, because it is immediate.
