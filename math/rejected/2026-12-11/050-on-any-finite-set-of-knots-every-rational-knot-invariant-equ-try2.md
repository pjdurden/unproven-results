# On any finite set of knots, every rational knot invariant equals some finite type invariant

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [050-on-any-finite-set-of-knots-every-rational-knot-invariant-equ-try2.lean](050-on-any-finite-set-of-knots-every-rational-knot-invariant-equ-try2.lean)

## Result

Let u be any rational-valued knot invariant. It can be any isotopy invariant at all: crossing number, unknotting number, or a 0/1 indicator of a knot type. Let L be any finite list of knots, given as braid closures. Then one finite type (Vassiliev) invariant v agrees with u on every knot in L.

Equivalently, the finite type invariants are dense in the space of all rational knot invariants, where the topology is pointwise agreement on finite sets. So any invariant, however non-perturbative, can be matched on any finite family of knots by a polynomial-type invariant.

## How it follows from the hypothesis

1. **Cube differences.** Fix a knot word w. For position sets B and S, define D(F,B,S) = Σ_{T⊆S} (-1)^|T| F(B∪T), where F(T) = v(n, flipAt T w). This satisfies D(F,B,S+a) = D(F,B,S) − D(F,B+a,S) (`cubeD_insert`). If B and T are disjoint, flipping B∪T is the same as flipping B and then T (`flipAt_union`). Flipping crossings does not change the length, validity or strand permutation of the word, so the result is again a knot word (`knot_flipAt`).
2. **Higher faces.** Suppose v has order ≤ m. Each base word is a knot word, so D vanishes on every face of size m+1 at every base B. The recursion from step 1 then makes D vanish on all larger faces as well (`cubeOrd_of_exact`, `ord_of_ft`).
3. **Algebra structure.** Write ∂F(X) = F(X) − F(X+a). For H = F·G, the difference H(X) − H(X+a) splits as ∂F·G + F(·+a)·∂G. The operator ∂ lowers the vanishing level by one (`cubeOrd_diff`), and the shift keeps it the same (`cubeOrd_shift`). A function that vanishes at level 0 is identically zero on the cube (`cubeD_zero_of`). Induction on the face then shows that an order ≤ m invariant times an order ≤ n invariant has order ≤ m+n (`cubeOrd_mul_aux`, `ft_mul`). A sum has order ≤ the maximum of the two orders (`ft_add`), and constants have order 0 (`ft_const`). So the finite type invariants form a ℚ-algebra (`isFT_const`, `isFT_add`, `isFT_mul`).
4. **Separation (where the hypothesis enters).** Take two knots a and q that are not isotopic. The Hypothesis provides a finite type invariant f with f(a) ≠ f(q). By step 3, the rescaled invariant (f − f(q))/(f(a) − f(q)) is still finite type. It equals 1 at a and 0 at q.
5. **Indicators.** Let L be a finite set of knots, none of them isotopic to a. Multiplying the invariants from step 4 over L gives a finite type invariant e with e(a) = 1 and e = 0 on L (`indicator`).
6. **Interpolation.** Induct on L and add one new knot a at a time. If a is isotopic to a knot already in L, the current v already matches u at a, because both are invariants. If not, replace v by v + (u(a) − v(a))·e (`main`).

## Why the hypothesis is needed

Step 4 is the only place where two non-isotopic knots get separated, and only the Hypothesis can do that. Steps 1 to 3 hold unconditionally, but they only combine invariants that already exist.

Apply the Result to a two-element list and the indicator invariant of an isotopy class, and the Hypothesis comes back exactly (`reverse`). So proving the Result outright would settle the open conjecture.

The new ingredient is the product rule in step 3. Sums and scalar multiples alone do not turn pairwise separation into interpolation on three or more knots, because the values could satisfy a fixed linear relation. Interpolation needs the Leibniz-type product rule on the cube of crossing changes.

```lean
def Result : Prop :=
  ∀ u : ℕ × BWord → ℚ, IsKnotInvariant u →
    ∀ L : Finset (ℕ × BWord), (∀ p ∈ L, IsKnotWord p) →
      ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
        ∀ p ∈ L, v p = u p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as Result: for every rational knot invariant u and every finite set L of knot words, some finite type invariant v agrees with u on L. It claims nothing extra. The "dense in the pointwise topology" sentence just rephrases this.
- **From the wild part: no, because it is a restatement.** The writeup shows Result → Hypothesis itself (`reverse`: apply Result to a two-element list with an isotopy-class indicator). So Result is logically equivalent to the open conjecture, just written as interpolation instead of separation. The forward direction is the standard algebra fact that a unital algebra of functions which separates points can interpolate any values on finite sets (the Lagrange / Chinese-remainder idea: build indicators from products, then take linear combinations). All the new math sits in the unconditional steps 1–3. The hypothesis is used exactly once, as pointwise separation, and nothing about knots goes beyond that. This is a reformulation of the hypothesis, not a consequence that comes from it. The authors' claim that "the new ingredient is the product rule" does not help: the product rule is classical.
- **Novelty: known.**
  - Finite type invariants form a filtered algebra (order i times order j has order ≤ i+j). This is well known and is the standard source of the primitive vs. decomposable split. See Alvarez–Labastida, [q-alg/9604010](https://arxiv.org/pdf/q-alg/9604010), and [Wikipedia: Finite type invariant](https://en.wikipedia.org/wiki/Finite_type_invariant).
  - Bar-Natan's survey [math/0408182](https://arxiv.org/pdf/math/0408182) lists "are finite type invariants dense in all invariants?" next to "do they separate knots?" as the standard open problems. Through the algebra structure the two are folklore-equivalent. So the Result is the density form of the same open conjecture.
  - The Lean formalization of the cube-difference product rule on braid words may be new as a formal artifact. It has no new mathematical content.
- **Verdict.** Not worth keeping as a result conditional on the wild hypothesis. At most it is a formalized proof that "separation ⇔ density" for this braid-word model.
- **Search run:** "Vassiliev invariants separate knots equivalent dense finite type invariants product of invariants of order m and n has order m+n".

Sources:
- [Wikipedia: Finite type invariant](https://en.wikipedia.org/wiki/Finite_type_invariant)
- [Bar-Natan, Finite Type Invariants (math/0408182)](https://arxiv.org/pdf/math/0408182)
- [Primitive Vassiliev Invariants and Factorization in Chern-Simons Perturbation Theory (q-alg/9604010)](https://arxiv.org/pdf/q-alg/9604010)
- [nLab: Vassiliev invariant](https://ncatlab.org/nlab/show/Vassiliev+invariants)
