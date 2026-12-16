# Sunflower conjecture implies dimension-free families of mutually antipodal points in l1 balls of Z^d

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [059-sunflower-conjecture-implies-dimension-free-families-of-mutu-try2.lean](059-sunflower-conjecture-implies-dimension-free-families-of-mutu-try2.lean)

## Result

For each r there is a constant C such that the following holds for every radius k and **every dimension d**. Any set of more than C^k integer points in the l1 ball of radius k in Z^d contains r distinct points x_1, ..., x_r, together with an integer centre m and a radius s, such that

- every x_i is at l1 distance exactly s from m, and
- every two distinct x_i, x_j are at l1 distance exactly 2s.

So the r points lie on a common l1 sphere and are pairwise diametrically opposite on it. In particular they form an equilateral set. The constant does not depend on d, although the number of integer points in the ball is unbounded as d grows.

## How it follows from the hypothesis

1. **Pigeonhole on norms.** Let C be the sunflower constant for r, and use 2(C+1) as the new constant. The norms of the points lie in {0, ..., k}. If each norm class j had at most C^j points, the total would be at most (k+1)(C+1)^k ≤ (2(C+1))^k. So some sphere of radius j contains more than C^j of the points.
2. **Signed cells.** Encode an integer a by the set cell(a) of nonzero integers from 0 to a, with a included. This set has |a| elements. Also cell(a) ∩ cell(b) = cell(gate(a,b)), where gate(a,b) is the median of 0, a, b.
3. **Coding points.** Encode x in Z^d by the disjoint union of its coordinate cells. This is injective, the code has size equal to the l1 norm of x, and an intersection of two codes is again the code of an integer point.
4. **Distance formula.** Summing over coordinates gives dist(x,y) + 2|code(x) ∩ code(y)| = norm(x) + norm(y).
5. **Apply the hypothesis.** The codes of the points of norm j, transported injectively to finite sets of naturals, form a j-uniform family with more than C^j members. The hypothesis gives r points whose codes have identical pairwise intersections.
6. **Decode the kernel.** By step 3 the kernel is the code of an integer point m, and it is contained in the code of each chosen point. Step 4 then gives dist(x_i, m) = j - norm(m) = s and dist(x_i, x_j) = 2j - 2 norm(m) = 2s.
7. **Degenerate case.** If fewer than two points are chosen, take m to be the point itself and s = 0.

## Why the hypothesis is needed

The single-exponential bound is used at full strength. The radius k is the uniformity of the coded family, the dimension d is the unrestricted size of the ground set, and C must depend on neither.

The classical Erdős-Rado argument, run through the same coding, gives only a bound of factorial type in k. Colouring pairs of points by their distance and using Ramsey's theorem also gives only factorial growth, already for r = 3.

The case of 0/1 vectors of weight k shows what is at stake. There the result says that more than C^k sets of size k contain r sets whose pairwise intersections all have the same size, which is the weak delta-system problem with a single-exponential bound.

The result is not a rewording of the hypothesis. It concerns signed integer points of varying norm, and its conclusion is purely metric. For example, the indicator vectors of {1,2}, {1,3}, {2,3} satisfy the conclusion with m = (1,1,1) and s = 1, but these three sets are not a sunflower.

```lean
/-- The l1 norm of an integer point. -/
def norm1 {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

/-- The l1 distance between two integer points. -/
def dist1 {d : ℕ} (x y : Fin d → ℤ) : ℕ := ∑ i, (x i - y i).natAbs

/-- For each `r` there is `C` such that, in every dimension `d` and for every
radius `k`, any set of more than `C ^ k` integer points of l1 norm at most `k`
contains `r` points lying on a common l1 sphere (centre `m`, radius `s`) which
are pairwise diametrically opposite, that is, at distance exactly `2 * s`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ d k : ℕ, ∀ P : Finset (Fin d → ℤ),
    (∀ x ∈ P, norm1 x ≤ k) → C ^ k < P.card →
      ∃ Q : Finset (Fin d → ℤ), Q ⊆ P ∧ Q.card = r ∧
        ∃ (m : Fin d → ℤ) (s : ℕ),
          (∀ x ∈ Q, dist1 x m = s) ∧
          ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → dist1 x y = 2 * s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.** The quantifiers agree: C depends only on r, and d, k and P are arbitrary. The strict bound C^k, the l1 norm at most k, the r distinct points, the integer centre m, the radius s and the pairwise distance 2s all agree too. The example {1,2}, {1,3}, {2,3} with m = (1,1,1), s = 1 is correct. The remarks under "Why the hypothesis is needed" are commentary and are not part of what Lean proves.

**FROM_WILD.** This is a close call. I answer NO because Result is a weakened restatement, not because the bound is decorative.
- **In its favour:** the single-exponential bound is used for all k, not at one instance. I found no known theorem that gives Result. The best bound I found for the weak 3-set version is (k!)^(1/2+ε), so Result appears to be open without the hypothesis.
- **Against it, the geometry is only a change of notation:**
  - The cell coding is an isometric embedding of the l1 lattice into finite sets under symmetric difference. Norm becomes cardinality, and gate becomes intersection.
  - Conversely, k-element sets are 0/1 vectors of norm k.
  - For r ≥ 3 the centre m is forced to be the coordinatewise median. It therefore stays inside the code, and is 0/1 for 0/1 vectors.
  - After the norm pigeonhole, Result is equivalent, up to the constant, to a statement about k-uniform set families: more than C^k sets contain r sets at equal pairwise distance with a common midpoint.
- **What that set statement says:**
  - For r = 3 the midpoint exists automatically. Result is then exactly the Erdős–Milner–Rado weak Δ-system conjecture, g(k,3) < c^k, which the sunflower conjecture trivially implies.
  - For r ≥ 4 it lies between a weak Δ-system and a sunflower: each element lies in at most 1 or at least r−1 of the chosen sets.
- **Conclusion:** the proof encodes the points, applies the hypothesis once, and discards part of its conclusion. The dimension-free feature is just the hypothesis's unrestricted ground set. The claim that the result "is not a rewording" is true only in that the conclusion is weaker. No new consequence is reached.

**NOVELTY.** I found no source with the l1-ball, common-centre, antipodal wording. This covers the formulation only, since the r = 3 content is the known weak Δ-system conjecture. The searches covered:
- weak Δ-systems with a C^k bound
- sunflowers with l1 balls, lattice points or equilateral sets
- integer-vector, multiset and metric versions of sunflowers
- equidistant points in balls of metric spaces

I worked from search summaries, not full papers. My one attempt to open a paper (arXiv 2209.07625) returned unreadable PDF data. That paper is the likeliest place for an overlapping metric statement, so it should be checked by hand.

Closest sources:
- [Axenovich, Fon-Der-Flaass, Kostochka, "On set systems without weak 3-Δ-subsystems"](https://kostochk.web.illinois.edu/docs/old/weakDelta.pdf): the conjecture g(n,3) < c^n and the bound (n!)^(1/2+ε).
- [Erdős problems page, "Weak Δ-systems"](https://fanchung.ucsd.edu/erdosprb/erdos/newproblems/WeakDeltaSystems.html)
- [arXiv 2209.07625](https://arxiv.org/pdf/2209.07625): reported to treat sunflowers as pairwise equidistant points in a metric space.
- [Naslund, "Upper Bounds For Families Without Weak Delta-Systems"](https://arxiv.org/pdf/2203.13370): the version for subsets of [n].
- [Alon, Shpilka, Umans, "On Sunflowers and Matrix Multiplication"](https://www.cs.tau.ac.il/~shpilka/publications/ASU11.pdf): sunflower conjectures in Z_D^n, related to Erdős–Rado.
- ["Every large set of equidistant (0,+1,−1)-vectors forms a sunflower"](https://www.researchgate.net/publication/220442092_Every_large_set_of_equidistant_0_1_-1-vectors_forms_a_sunflower): a signed-vector analogue of Deza's theorem.
