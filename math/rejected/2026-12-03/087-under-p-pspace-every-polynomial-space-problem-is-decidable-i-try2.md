# Under P = PSPACE, every polynomial-space problem is decidable in time O(r^n) for every r > 1

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [087-under-p-pspace-every-polynomial-space-problem-is-decidable-i-try2.lean](087-under-p-pspace-every-polynomial-space-problem-is-decidable-i-try2.lean)

## Result
Assume P = PSPACE. Take any decision problem on binary strings that a finite TM2 machine decides in polynomial space, and any real base r > 1. Then some finite TM2 machine decides the problem in at most C·r^n steps on every input of length n, for some constant C. Equivalently, every PSPACE problem is in DTIME(2^{εn}) for every ε > 0. This includes quantified Boolean formulas and perfect play in generalized games. Without the hypothesis, the only known general way to simulate polynomial space takes 2^{poly(n)} time. Whether PSPACE ⊆ DTIME(2^{εn}) holds for every ε is an open question.

## How it follows from the hypothesis
1. Fix a problem f in PSPACE and a base r > 1. The hypothesis gives a Mathlib polynomial-time TM2 decider P for f, with a time polynomial q ∈ ℕ[X].
2. (`poly_eval_le`) For every n, q(n) ≤ q(1)·(n^d + 1), where d = deg q. To see this, write q(n) = Σ_{i≤d} c_i n^i. Each n^i with i ≤ d satisfies n^i ≤ n^d + 1. Since q(1) = Σ c_i, the right side equals Σ c_i (n^d + 1).
3. (`pow_le_mul_geom`) For every d there is a constant C with n^d ≤ C·r^n for all n. Mathlib's `isLittleO_pow_const_const_pow_of_one_lt` gives n^d = o(r^n), so n^d = O(r^n). This yields a constant c and a threshold N with n^d ≤ c·r^n for n ≥ N. For n < N, n^d ≤ N^d ≤ N^d·r^n. So C = max(c, 0) + N^d works for every n.
4. (`poly_le_mul_geom`) Steps 2 and 3, together with 1 ≤ r^n, give q(n) ≤ q(1)(C+1)·r^n for all n.
5. Repackage P as a `TM2ComputableInTime` decider whose time function is n ↦ q(n). Step 4 bounds this function by C'·r^n.

## Why the hypothesis is needed
Without the hypothesis, the best known general way to run a polynomial-space machine is to walk through its configuration graph. That takes 2^{p(n)} time, and p can have any degree. No unconditional result places PSPACE inside DTIME(2^{εn}) for even one ε, let alone for all of them. The hypothesis supplies the only time bound in the proof. The remaining steps turn that polynomial bound into a single bound C·r^n that holds at every input length. The Result is not known to imply P = PSPACE, so it is a weaker-looking consequence rather than a restatement.

```lean
/-- `f` is decided by a finite TM2 machine (input encoded as itself, output bit `b` as `[b]`)
whose running time on inputs of length `n` is at most `T n` steps. -/
def DecidableWithin (f : List Bool → Bool) (T : ℕ → ℝ) : Prop :=
  ∃ P : Turing.TM2ComputableInTime (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ n : ℕ, (P.time n : ℝ) ≤ T n

/-- Every polynomial-space decision problem is decidable in time `C * r ^ n` for every
base `r > 1`, that is, in time `2 ^ (ε n)` for every `ε > 0`. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, DecidableWithin f (fun n => C * r ^ n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping.**

- **Match.** The English matches the Lean Result. Both say: for every f in InPSPACE and every real r > 1, there is a constant C and a finite TM2 decider whose running time at length n is at most C·r^n, for all n. The English says "equivalently DTIME(2^{εn}) for every ε > 0." That is the same statement, since r = 2^ε. It claims nothing beyond the Lean.

- **From the wild part.** The hypothesis is only used decoratively, so the answer is NO. The argument has two parts:
  1. Apply the hypothesis to get a polynomial-time decider for f. That is just "f ∈ P," which restates the hypothesis.
  2. Bound the polynomial by C·r^n. This is a standard fact (n^d = o(r^n)) that has nothing to do with P vs PSPACE.

  So the Result is the hypothesis weakened from "every PSPACE problem is in P" to "every PSPACE problem is in a superclass of P." P ⊆ ⋂_{ε>0} DTIME(2^{εn}) is textbook material. Nothing in the proof uses anything about space or about PSPACE beyond what the hypothesis hands over directly.

  The write-up says the Result "is not known to imply P = PSPACE." That only shows it is a weaker statement, not that it is a deep one. It is also true that "PSPACE ⊆ SUBEXP" is open unconditionally. That does not make this derivation nontrivial: any statement of the form "Hypothesis ⇒ a superset of P contains PSPACE" would count as open in the same sense. Every piece of content comes from the hypothesis itself, and the rest is padding with an asymptotic bound.

- **Novelty.** The fact is folklore and immediate: P = PSPACE gives PSPACE = P ⊆ SUBEXP. One web search ("P = PSPACE implies PSPACE subset subexponential time DTIME(2^{εn})") found no paper stating it. That is because it is too trivial to state, not because it is new. It follows from the standard definitions, with P as the union of DTIME(n^k) (Wikipedia, P), plus the fact that polynomials grow slower than exponentials. A side note: the search tool's own summary wrongly claimed that P = PSPACE gives one fixed exponent k for all of PSPACE. The correct and sufficient version is one exponent per problem.

Sources:
- [P (complexity) – Wikipedia](https://en.wikipedia.org/wiki/P_(complexity))
- [Time hierarchy theorem – Wikipedia](https://en.wikipedia.org/wiki/Time_hierarchy_theorem)
- [Talk:PSPACE – Wikipedia](https://Www.Wikipedia.org/wiki/Talk:PSPACE)
- [arXiv 2304.14575 (Critique of "Separation of PSPACE and EXP")](https://arxiv.org/pdf/2304.14575)
