# In a connected 2-dimensional CW complex, a nontrivial higher homotopy group in any connected subcomplex forces one in the whole complex

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [044-in-a-connected-2-dimensional-cw-complex-a-nontrivial-higher-try1.lean](044-in-a-connected-2-dimensional-cw-complex-a-nontrivial-higher-try1.lean)

## Result
Let C be a connected CW complex of dimension at most 2, sitting inside a Hausdorff space. Suppose some connected subcomplex E of C has a nontrivial homotopy group π_n(E, e) for some n ≥ 2 and some basepoint e. Then C also has a nontrivial homotopy group π_m(C, c) for some m ≥ 2 and some basepoint c.

Put another way, adding cells of dimension at most 2 to a connected complex can never kill every higher homotopy group that the smaller piece already had. If E has a nontrivial higher homotopy group, then every connected 2-dimensional complex built from E by attaching cells still has one.

## How it follows from the hypothesis
1. Fix X, the complex C, the dimension bound, connectedness of C, a connected subcomplex E, and n ≥ 2, e ∈ E with π_n(E, e) nontrivial.
2. Suppose, for contradiction, that no π_m(C, c) with m ≥ 2 is nontrivial.
3. Then every such π_m(C, c) is a subsingleton (`not_subsingleton_iff_nontrivial`), so C is aspherical.
4. The hypothesis, applied to C (connected, dimension ≤ 2, aspherical) and the connected subcomplex E, says E is aspherical. In particular π_n(E, e) is a subsingleton.
5. This contradicts the nontriviality from step 1 (`not_nontrivial_iff_subsingleton`).
6. The converse also holds. Assume Result, and suppose C is aspherical but π_n(E, e) is nontrivial. Result gives a nontrivial π_m(C, c), which contradicts asphericity of C. So Result and Hypothesis are equivalent.

## Why the hypothesis is needed
The proof uses no topology beyond the hypothesis itself. Whether attaching 2-cells can make every higher homotopy group vanish is exactly Whitehead's open problem. Step 6 shows Result is logically equivalent to the hypothesis. So proving Result without it would settle the Whitehead asphericity conjecture, and that argument would not come from Mathlib.

Honest assessment: the derivation is short. Result is close to a contrapositive reformulation of the hypothesis, and the equivalence in step 6 confirms that. I chose it because every step can be carried fully in Mathlib. Stronger consequences, such as statements about specific complexes like spheres, would need computations of π_2 that Mathlib does not have. This was written without access to a Lean compiler, so the code below has not been checked by Lean.

```lean
open Topology Topology.RelCWComplex

/-- In a connected CW complex of dimension at most 2, a nontrivial higher homotopy group
in a connected subcomplex forces a nontrivial higher homotopy group in the whole complex. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    (∃ n : ℕ, 2 ≤ n ∧ ∃ e : E.carrier, Nontrivial (HomotopyGroup (Fin n) E.carrier e)) →
    ∃ m : ℕ, 2 ≤ m ∧ ∃ c : C, Nontrivial (HomotopyGroup (Fin m) C c)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement says the same thing as Result. C is a connected CW complex of dimension at most 2 inside a Hausdorff space. E is a connected subcomplex with some nontrivial π_n (n ≥ 2), and the conclusion is that some π_m(C) (m ≥ 2) is nontrivial. The "put another way" paragraph rephrases this without adding anything. The submission's own step 6 is right: Result and Hypothesis are logically equivalent.
- **FROM_WILD:** Result is just the contrapositive of the Hypothesis. "Not aspherical" is the negation of "all π_n are subsingletons", using `not_subsingleton_iff_nontrivial`. The proof is about three lines of logic and uses no topology. So the Hypothesis is not used to reach anything new. It is restated, and the restatement is the wild claim itself. The author admits this ("close to a contrapositive reformulation"). This is not a consequence worth keeping.
- **NOVELTY:** This is the standard statement of Whitehead's 1941 asphericity question, in contrapositive form. It is not a new result. Sources:
  - [Wikipedia: Whitehead conjecture](https://Www.wikipedia.org/wiki/Whitehead_conjecture)
  - Kawauchi, [arXiv:2303.04368](https://arxiv.org/abs/2303.04368v1), which states the conjecture in this form and claims a proof that has not been checked
  - [Cambridge PCPS paper on 2-dimensional aspherical complexes](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95)
  - Pasku, [arXiv:2107.12293](https://arxiv.org/pdf/2107.12293)
  
  For a connected 2-complex, being aspherical is the same as π₂ = 0, a standard fact. So Result's "some m ≥ 2" adds nothing beyond π₂.
- **Verdict:** Reject. It is a tautological rewording of the open hypothesis.
