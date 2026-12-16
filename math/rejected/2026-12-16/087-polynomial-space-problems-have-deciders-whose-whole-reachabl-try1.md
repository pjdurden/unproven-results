# Polynomial-space problems have deciders whose whole reachable state space is polynomially small

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [087-polynomial-space-problems-have-deciders-whose-whole-reachabl-try1.lean](087-polynomial-space-problems-have-deciders-whose-whole-reachabl-try1.lean)

## Result

For every decision problem `f` solvable in polynomial space there is a single machine `M` and a single polynomial `q` such that, on every input `a`, `M` halts with output `f a` **and** the set of configurations `M` ever enters during that run is finite with at most `q(|a|)` elements.

Read outside Lean: if perfect play in a generalized board game is decidable in polynomial space, then it is decidable by an algorithm whose entire reachable state space (every position-plus-internal-state it ever visits, over the whole run) has only polynomially many members, rather than the exponentially many configurations a space-bounded search may traverse. The claim is about the size of the explored state space, not about running time, and is stated with no reference to time bounds.

## How it follows from the hypothesis

1. Let `f` be in PSPACE. The hypothesis hands us a polynomial-time machine `M` for `f`, with time polynomial `time` and, for each input `a`, a run of some length `S ≤ time(|a|)` from `initList` to the halting configuration `haltList [f a]`.
2. The halting configuration has no label, and `TM2.step` on a labelless configuration is `none`: once the machine reaches it, the iterated step function is dead.
3. Hence `(flip bind step)^[S + 1] (some init) = none`, and since `bind none = none`, every iterate past `S` is `none` (induction on the excess).
4. Therefore every configuration in the reachable set `{c | ∃ n, iterate^[n] (some init) = some c}` is already produced at some step `n ≤ S`: no configuration is first seen late.
5. So `some '' reached` is contained in the image of the finite set `Set.Iic S` under `n ↦ iterate^[n] (some init)`. That image is finite, so `reached` is finite (`some` is injective) and `reached.ncard ≤ (Set.Iic S).ncard = S + 1`.
6. With `S ≤ time(|a|)` from step 1, the uniform polynomial `q = time + 1` works for every input, and the same `M` certifies correctness via `TM2Outputs`.

## Why the hypothesis is needed

Steps 2 to 5 are machine-independent counting facts: they convert a halting run of length `S` into a reachable state space of size at most `S + 1`. What they need as input is a halting run of polynomial length. A polynomial-space machine supplies only a bound on the stack contents of each configuration, and the number of configurations compatible with space `p(n)` is exponential in `p(n)`; nothing in Mathlib, and no unconditional theorem, bounds how many of them a space-bounded run actually visits (a PSPACE machine solving a game by exhaustive search visits exponentially many). Only `P = PSPACE` converts the space bound into a polynomial run length, which the counting argument then converts into a polynomial bound on the explored state space. Conversely, a polynomially small reachable state space is a strong statement: a deterministic halting run cannot repeat a configuration, so such a bound pins the run down to polynomially many steps.

```lean
/-- The set of configurations the machine underlying `M` ever enters while running on the
binary input `a`. -/
def reachedCfgs (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) :
    Set (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
  {c | ∃ n : ℕ, (flip bind (Turing.TM2.step M.tm.m))^[n]
      (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c}

/-- Every polynomial-space decision problem is decided by a single machine whose reachable
configuration set, on every input, is finite and of polynomially bounded size. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ),
      ∀ a : List Bool,
        Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
            (some [M.outputAlphabet.symm (f a)])) ∧
          (reachedCfgs M a).Finite ∧ (reachedCfgs M a).ncard ≤ q.eval a.length
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **Restatement, not a consequence.** For a *deterministic* machine that halts, a configuration can never repeat (repetition ⇒ infinite loop), so the reachable configuration set is in bijection with the time steps of the run: |reached| = S+1 where S is the run length. "Reachable configuration set has ≤ q(n) elements" is therefore *literally the same statement* as "runs in polynomial time", with the step counter renamed as a cardinality. Steps 2–5 of the derivation are exactly this renaming, and step 6 plugs in the hypothesis. The hypothesis is used in the most trivial possible way: it hands over a poly-time machine, and the Result re-reports its time bound in configuration-counting clothing. The write-up concedes this itself ("Conversely, a polynomially small reachable state space ... pins the run down to polynomially many steps") ,  i.e. Result ⟺ P = PSPACE. Per the rubric (restatement / trivially instantiated use), FROM_WILD is NO.
- **English overclaims.** The gloss asserts "The claim is about the size of the explored state space, not about running time, and is stated with no reference to time bounds." That is false in substance: for deterministic halting runs the explored-state-space size *is* the running time (+1). The English sells the result as a space-exploration statement independent of time, which is more than (and misleading about) what `Result` says. The rhetorical contrast with "the exponentially many configurations a space-bounded search may traverse" likewise trades on the reader not noticing that traversal count = time. Formal sentence matches; the framing does not, so MATCH is NO.
- **Known mathematics.** Both ingredients are textbook: (a) a deterministic machine's running time is at most the number of distinct configurations, since a repeat means looping ,  [MIT 6.045 lec19](https://people.csail.mit.edu/rrw/6.045-2020/lec19-color.pdf), [MIT 6.1400 lec21](https://people.csail.mit.edu/rrw/6.1400-2025/lec21-color.pdf); (b) space s(n) gives 2^O(s(n)) configurations, whence DSPACE(s) ⊆ DTIME(2^O(s)) and PSPACE ⊆ EXP ,  [Cornell CS6810 lec6](https://courses.cs.cornell.edu/cs6810/2021fa/lec6.pdf), [UW CSE431 lecture10](https://homes.cs.washington.edu/~anuprao/pubs/431/lecture10.pdf), [Oxford CC slides6](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/2018-19/slides6.pdf), [UMD lecture6](https://www.cs.umd.edu/~jkatz/complexity/f11/lecture6.pdf) (deterministic configuration graph has out-degree 1, unique path to halt). Searches run: "configuration graph deterministic Turing machine number of distinct configurations equals running time PSPACE exponentially many configurations"; "\"P = PSPACE\" equivalent \"polynomially many configurations\" reachable configuration space polynomial time characterization". No paper states this as a named theorem because it is a definitional identity, not a result worth stating.
- **Verdict: not worth keeping.** The only non-vacuous content is the Mathlib-level bookkeeping that `TM2.step` on a labelless halting configuration is `none` and that all later iterates stay `none` ,  formalization plumbing, not mathematics. Any hypothesis implying a polynomial time bound would yield this identically; P = PSPACE is decorative.
