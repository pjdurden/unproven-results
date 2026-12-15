# Loop-free nondeterministic machines with only exponentially many reachable configurations have polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [084-loop-free-nondeterministic-machines-with-only-exponentially-try2.lean](084-loop-free-nondeterministic-machines-with-only-exponentially-try2.lean)

## Result

Call a nondeterministic machine *loop-free* on an input `x` if no configuration reachable from the initial configuration can return to itself in a positive number of steps, and say it has an *exponential configuration space* if, on inputs of length `n`, the set of all reachable configurations fits inside a finite set of size at most `2^(n^k+k)`.

Result: every language accepted by such a machine has polynomial-size, constant-depth threshold circuits. Note that **no running-time bound whatsoever is assumed**: the hypotheses are purely about the size of the reachable configuration space and about the absence of cycles. A machine whose reachable configuration space has size `2^(poly)` is exactly a machine working in polynomial space (state times tape contents times head position), so the statement says: loop-free polynomial-space nondeterministic computation, however long it runs, is captured by constant-depth threshold circuits of polynomial size.

## How it follows from the hypothesis

1. `path_fn`: from `M.Reach t c c'` extract an actual path, a function `f : ℕ → M.Cfg` with `f 0 = c`, `f t = c'` and `M.Step (f i) (f (i+1))` for every `i < t`. Induction on `t`, prepending the first step.
2. `reach_of_path`: along such a path, `M.Reach m (f i) (f (i+m))` for all `i + m ≤ t`. Induction on `m`, chaining single steps.
3. In particular every `f i` with `i ≤ t` is reachable from `M.init x`, i.e. satisfies `M.Visits x (f i)`, so all of `f 0, ..., f t` lie in the given finite set `S`.
4. `key`: if `a < b ≤ t` and `f a = f b`, then step 2 gives `M.Reach (b-a) (f a) (f a)`, a positive-length cycle through a reachable configuration, contradicting loop-freeness.
5. Pigeonhole (`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`): if `t` exceeded `S.card`, the `t+1` configurations `f 0, ..., f t` could not be distinct, and step 4 forbids a repetition. Hence `t < S.card ≤ 2^(n^k+k)`.
6. `nexp_of_configExp`: therefore *every* computation path of `M` on `x` has length at most `2^(x.length^k+k)`; keeping the same machine, the same `k` and the same acceptance equivalence, the language is in `InNEXP`. This is where a purely spatial assumption is converted into a temporal one.
7. `main`: the hypothesis applied to that NEXP membership yields `InTC0 L`.

## Why the hypothesis is needed

The hypothesis supplies the only circuit upper bound available anywhere in the argument; steps 1 to 6 are pure machine combinatorics and produce no circuit at all. Conversely the result is not a restatement of the hypothesis in disguise: the configuration-space assumption is not implied by an exponential time bound (a machine running for `2^(n^k)` steps with branching factor `b` can reach up to `b^(2^(n^k))` configurations, doubly exponentially many), so `Result` is not simply `Hypothesis` re-indexed, and conversely the result covers machines with no time bound at all, whose halting time is only bounded a posteriori by the pigeonhole argument. Unconditionally, `Result` would give polynomial-size threshold circuits for every loop-free polynomial-space computation, which is open; nothing in Mathlib proves it.

```lean
/-- The configurations the machine can reach on input `x`. -/
def NTM.Visits (M : NTM) (x : List Bool) (c : M.Cfg) : Prop :=
  ∃ t : ℕ, M.Reach t (M.init x) c

/-- No reachable configuration lies on a computation cycle of positive length. -/
def NTM.LoopFree (M : NTM) (x : List Bool) : Prop :=
  ∀ (t : ℕ) (c : M.Cfg), M.Visits x c → M.Reach t c c → t = 0

/-- On inputs of length `n`, all reachable configurations fit in a finite set of
size at most `2 ^ (n ^ k + k)`: an exponential configuration space, i.e. the
machine works in polynomial space. No bound on the running time is imposed. -/
def NTM.ExpConfigs (M : NTM) (k : ℕ) : Prop :=
  ∀ x : List Bool, ∃ S : Finset M.Cfg,
    S.card ≤ 2 ^ (x.length ^ k + k) ∧ ∀ c : M.Cfg, M.Visits x c → c ∈ S

/-- Languages accepted by loop-free nondeterministic machines whose reachable
configuration space is only exponentially large. -/
def InConfigExp (L : Set (List Bool)) : Prop :=
  ∃ (M : NTM) (k : ℕ), M.ExpConfigs k ∧
    ∀ x : List Bool, M.LoopFree x ∧ (x ∈ L ↔ M.Accepts x)

/-- Every language accepted by a loop-free nondeterministic machine with an
exponential configuration space has polynomial-size, constant-depth threshold
circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InConfigExp L → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **Match.** The English and the Lean agree: `InConfigExp` (loop-free + reachable configs contained in a set of size ≤ 2^(n^k+k), no time bound) → `InTC0`. The prose gloss "exactly a machine working in polynomial space" is an informal reading of the Finset-cardinality condition, not an extra formal claim, so it doesn't overreach.
- **Not from the wild part.** The entire content of the derivation is `InConfigExp ⊆ InNEXP`, then a bare instantiation of `Hypothesis`. That containment is the standard textbook space-to-time bound: a halting/loop-free machine cannot repeat a configuration, so its running time is bounded by the number of configurations (NSPACE(s) ⊆ NTIME(2^O(s)); PSPACE ⊆ EXP ⊆ NEXP). So `Result` is a special case of `Hypothesis` restricted to a sub-class of NEXP, reached by known mathematics; the hypothesis is used in exactly the trivial "apply to the premise you just verified" way, and steps 1–6 produce no circuit at all. The referee's own defence ("the config-space assumption is not implied by an exponential time bound") argues the premise is *stronger*, which is precisely what makes `Result` a weakening ,  a special case ,  rather than new leverage on the wild claim. The "no time bound is assumed" framing is cosmetic: the bound is immediate from the stated hypotheses.
- **Novelty.** The space→time pigeonhole is standard lecture-note material (Cornell CS6810, UW CSE 431), and NEXP ⊄ TC0 is a well-documented open problem (THR∘THR frontier, Williams' ACC program, sparse-TC0 derandomization). Nothing here is new; the only non-standard element is the choice to re-express NEXP membership via config-space size, which is a presentational variant.

Verdict: discard. Conditional-on-a-wild-hypothesis restriction to a subclass, with a textbook lemma doing the only work.

Sources: [Cornell CS6810 lec6](https://courses.cs.cornell.edu/cs6810/2021fa/lec6.pdf), [UW lecture10](https://homes.cs.washington.edu/~anuprao/pubs/431/lecture10.pdf), [arXiv 1805.10698](https://arxiv.org/pdf/1805.10698.pdf), [arXiv 1401.2444](https://arxiv.org/pdf/1401.2444), [arXiv 1709.07635](https://arxiv.org/pdf/1709.07635), [ECCC 2018/199](https://eccc.weizmann.ac.il/report/2018/199/download)
