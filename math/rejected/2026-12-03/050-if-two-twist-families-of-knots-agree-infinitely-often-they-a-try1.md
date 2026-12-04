# If two twist families of knots agree infinitely often, they agree everywhere

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [050-if-two-twist-families-of-knots-agree-infinitely-often-they-a-try1.lean](050-if-two-twist-families-of-knots-agree-infinitely-often-they-a-try1.lean)

## Result

Fix a braid word `w` on `n` strands and a generator index `i`. The **twist family** is the sequence of knots

  K_k = closure of σ_i^(2k+1) · w  (k = 0, 1, 2, ...).

Each step of the family adds one full twist to the two strands at a crossing. Take two such families K_k and K'_k, each made of knots. Suppose K_k and K'_k are isotopic for infinitely many k. Then K_k and K'_k are isotopic for every k.

## How it follows from the hypothesis

1. **Counting flipped crossings.** Take the word σ_i^L ++ w and change the crossings at positions T, where T is contained in the first m+1 positions. When L ≥ m+1 + |T|, each σ_i⁻¹ produced this way cancels against a following σ_i. The result is isotopic to σ_i^(L-2|T|) ++ w (lemmas `iso_C`, `flipAt_append`, `flipAt_rep`, `nf_flip`). Changing crossings does not change the strand permutation, so every word involved is still a knot (`flipAt_fst`, `knot_fst`).
2. **Finite type means a vanishing finite difference.** Let v be a finite type invariant of order ≤ m. Apply the defining identity to K_{k+m+1} with S equal to the first m+1 positions. By step 1, the term for T equals v(K_{k+m+1-|T|}). So ∑_{T⊆S} (-1)^{|T|} v(K_{k+m+1-|T|}) = 0 (`family_sum`). An induction over S shows this sum is the (m+1)-th forward difference of k ↦ v(K_k) (`sum_powerset_eq_Dn`).
3. **Applying the same identity to both families.** Let g(k) = v(K_k) - v(K'_k). The (m+1)-th forward difference of g is zero.
4. **Discrete polynomial rigidity.** If some iterated forward difference of g : ℕ → ℚ vanishes, then g is identically zero, or g is eventually ≥ ε, or g is eventually ≤ -ε, for some ε > 0. The proof is by induction, using the Archimedean property (`grow`, `tri`). So if g vanishes at infinitely many k, then g is identically zero (`zero_of_inf`).
5. **Using the coincidences.** Wherever K_k and K'_k are isotopic, g(k) = 0, because v is an invariant. That happens for infinitely many k, so g = 0 everywhere. Hence v(K_k) = v(K'_k) for every k and every finite type invariant v.
6. **Using the hypothesis.** Since K_k and K'_k share all finite type invariants, the hypothesis says they are isotopic, for every k.

## Why the hypothesis is needed

Steps 1 to 5 show that all finite type invariants agree on K_k and K'_k. They say nothing about isotopy. No known unconditional argument turns infinitely many isotopic pairs into isotopy at every k. The isotopies at the matching indices need not respect the twisting circle, so they cannot be moved to other indices. The hypothesis supplies exactly the missing step: from "all Vassiliev invariants agree" to "isotopic".

```lean
/-- The twist family: the closure of `σ_i^(2k+1) · w` on `n` strands. -/
def twist (n i : ℕ) (w : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k + 1) (i, true) ++ w)

/-- Two twist families of knots that are isotopic for infinitely many twist numbers
are isotopic for all twist numbers. -/
def Result : Prop :=
  ∀ (n i n' i' : ℕ) (w w' : BWord),
    (∀ k, IsKnotWord (twist n i w k)) → (∀ k, IsKnotWord (twist n' i' w' k)) →
    {k : ℕ | Isotopic (twist n i w k) (twist n' i' w' k)}.Infinite →
    ∀ k, Isotopic (twist n i w k) (twist n' i' w' k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. MATCH.** The English matches Result. A twist family is the closure of σ_i^(2k+1)·w. Both families must consist of knots, which `IsKnotWord` checks for every k. If the two families are isotopic for infinitely many k, Result says they are isotopic for all k. `Isotopic` is Markov equivalence, which means oriented isotopy. The English claims nothing beyond that.

**2. FROM_WILD: NO.** I'm not sure here, and the instructions say to answer NO when unsure. My reasons:
- **Steps 1–5 are known mathematics.** Dean and Trapp showed that a Vassiliev invariant of degree ≤ m is a polynomial of degree ≤ m along any twist sequence. If two such polynomials agree at infinitely many points, they are equal. So "all finite type invariants agree for every k" is unconditional.
- **The hypothesis does only one job.** It turns "all invariants agree" into "isotopic". That is the routine way to apply it, not a new idea.
- **Result itself probably holds without the hypothesis.** Here is a sketch, which I have not checked in detail:
  - K_k comes from −1/k surgery on an unknotted circle c that goes around two strands with linking number 2. So c is not a meridian, and by Kouno–Motegi–Shibuya the twisted knots are pairwise distinct.
  - Suppose K_0 ∪ c is hyperbolic. For large k, the core of the filling is the unique shortest geodesic in the complement of K_k, so an isometry between the knot complements carries core to core. That gives a homeomorphism of the link exteriors.
  - A link complement has finitely many symmetries, so one homeomorphism h works for infinitely many k. Then h matches the meridian and longitude of c with those of c′, and the meridians of the knots (Gordon–Luecke). So h extends to every filling, and K_k ≅ K′_k for all k.
  - The Seifert-fibered and toroidal cases need a case-by-case check, but nothing in them looks like it needs anything new.

  If that argument holds, Result does not depend on the conjecture. In any case, Result is a much weaker statement than "Vassiliev invariants classify knots".

**3. NOVELTY: NOT FOUND.** One search: "twist families of knots isotopic for infinitely many twists then for all twists Vassiliev invariants polynomial in twist number". It found Dean–Trapp polynomiality, Eisermann's characterization of finite type invariants by twist sequences, and Chrisman's twist lattices for virtual knots. None of them states the "isotopic infinitely often ⇒ isotopic always" result. I found no literature on the hyperbolic Dehn filling argument either; I reasoned that part myself.

**Verdict:** not worth keeping. It is a conditional wrapper around a known polynomiality lemma, and the conclusion is probably reachable through geometrization.

Sources:
- [Eisermann, geometric characterization of Vassiliev invariants (twist sequences, Dean/Trapp)](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/geomchar.pdf)
- [Trapp, twist sequences and Vassiliev invariants (JKTR)](https://worldscientific.com/doi/10.1142/S0218216594000289)
- [Chrisman, twist lattices for long virtual knots](https://arxiv.org/pdf/0908.1538)
- [Vassiliev invariants for knot families](https://arxiv.org/pdf/2508.02385)
