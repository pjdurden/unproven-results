# A Monster 24-manifold whose functorial rational invariants of dimension below 70 are Monster-fixed, with no orbit of size 2 to 70, and whose two genus densities differ off any countable set of orbits

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [038-a-monster-24-manifold-whose-functorial-rational-invariants-o-try2.lean](038-a-monster-24-manifold-whose-functorial-rational-invariants-o-try2.lean)

## Result
There is a closed connected smooth string 24-manifold M with A-hat genus 1 and A-hat(M, TM) = 0, and a smooth action of the Monster on M, such that:

1. Every nonidentity element of the Monster moves some point of M.
2. Every (covariant) functor H from topological spaces to rational vector spaces with H(M) finite-dimensional of dimension less than 70 is blind to the action: every element of the Monster induces the identity on H(M). In particular, the Monster acts trivially on each rational homology group of M whose Betti number is at most 69.
3. Every orbit is either a single fixed point or has at least 71 points.
4. For an embedding and orientation computing the two genera, and any given countable family of Monster orbits, the A-hat density and the twisted A-hat density disagree at some point lying outside that family.

## How it follows from the hypothesis
1. The order of the Monster is divisible by 71, so Cauchy's theorem gives an element x of order 71. The kernel of any homomorphism from G to a monoid is normal. By simplicity, a homomorphism that kills x kills all of G (`monster_trivial`).
2. Let T be a rational endomorphism with T^71 = 1 on a space of dimension below 70. Its minimal polynomial divides Φ₇₁(X)(X − 1). Since Φ₇₁ is irreducible of degree 70 and the minimal polynomial divides the characteristic polynomial, Φ₇₁ does not divide the minimal polynomial. So the minimal polynomial divides X − 1, and T = 1 (`end_trivial`).
3. A functor H turns the action into a homomorphism from G to End H(M) (`repHom`). Steps 1 and 2 make it trivial.
4. A permutation of fewer than 71 points with 71st power 1 is the identity, because 71 does not divide m! for m < 71 (`perm_trivial`). With step 1, every orbit of size below 71 is a fixed point (`orbit_bound`).
5. Hausdorff measure of dimension 24 gives measure zero to countable sets (`area_null`, `comap_null`), so two forms whose top coefficients agree off a countable set have equal integrals (`integrate_congr`).
6. A countable family of Monster orbits is a countable set. If the two densities agreed off it, step 5 would give 1 = A-hat(M) = A-hat(M, TM) = 0.

## Why the hypothesis is needed
Existence of a manifold with these two genera and a faithful Monster action is the open claim. Items 2 and 3 use the simplicity of the Monster and the prime 71 in its order. Item 4 uses the two prescribed genera, 1 and 0, on the same manifold that carries the action. The string condition is carried along and not used in the argument.

```lean
open CategoryTheory

/-- A closed connected string 24-manifold with the two prescribed genera and a smooth Monster
action that is invisible to rational functorial invariants of dimension below 70, has no
orbit of size 2 to 70, and for which the two genus densities differ off any countable family
of orbits. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧
      (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
      (∀ g : G, g ≠ 1 → ∃ p : M, g • p ≠ p) ∧
      (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
        (v : (p : M) → Fin 24 → TangentSpace I24 p),
        ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
          ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
        Function.Injective f ∧
        IsOrientedFrame f v ∧
        ahatGenus f v = 1 ∧
        ahatGenusTwisted f v = 0 ∧
        ∀ C : Set M, C.Countable →
          ∃ p : M, (∀ c ∈ C, p ∉ MulAction.orbit G c) ∧
            topCoeff (ahatForm f v p) ≠ topCoeff (ahatForm f v p * chForm f v p)) ∧
      (∀ p : M, (∀ g : G, g • p = p) ∨ 71 ≤ Nat.card (MulAction.orbit G p)) ∧
      ∃ a : G → C(M, M), (∀ g p, a g p = g • p) ∧
        ∀ H : TopCat.{0} ⥤ ModuleCat.{0} ℚ,
          Module.Finite ℚ (H.obj (TopCat.of M)) →
          Module.finrank ℚ (H.obj (TopCat.of M)) < 70 →
          ∀ g : G, H.map (TopCat.ofHom (a g)) = 𝟙 (H.obj (TopCat.of M))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- Each of the four items corresponds to a conjunct of Result. Finiteness of G gives finite orbits, so `71 ≤ Nat.card` is a real bound.
- The homology remark follows by taking H to be rational singular homology.
- The title phrase "densities differ off any countable set of orbits" can be misread as "differ everywhere off the set". Lean, and item 4, give only one point of disagreement outside each countable family. I read the title through item 4.
- "Every functor" means functors on `TopCat.{0}` to `ModuleCat.{0} ℚ`. This is a minor point.

**FROM_WILD**
- **Restatement.** Result implies Hypothesis. It has the same M, string condition, f, v, genera and G, and the clause `g ≠ 1 → ∃ p, g • p ≠ p` is faithfulness. Hypothesis implies Result by attaching facts that hold automatically. So the two are equivalent, and Result is the conjecture with extra conjuncts. The existential is wild only because it is copied over.
- **Items 2 and 3 do not use the geometry.** They hold for any action of the Monster on any space or set. They need only simplicity and 71 dividing |G|. The manifold, dimension 24, string condition, smoothness and genera play no role. In item 2 the functor only serves to produce a homomorphism G → GL_n(Q).
- **Items 2 and 3 are far weaker than known facts.** The smallest nontrivial rational representation of the Monster has dimension 196883, against "below 70" here. The smallest nontrivial orbit has about 9.7·10^19 points, against 71 here. They are therefore known mathematics in a much weaker form.
- **Item 4 does not use the Monster.** A countable family of orbits of a finite group is a countable set, which is null for 24-dimensional Hausdorff measure. Integrals 1 and 0 then force disagreement off it. The same argument works for the known manifold of Mahowald–Hopkins, with any finite group or none.
- **No interaction.** The group facts and the genus fact are independent. Nothing combines the action with the genera, for example through equivariant indices, fixed-point formulas or McKay–Thompson series. The stated reason for the hypothesis concedes that the string condition is unused, and the action and the genera enter only in separate conjuncts.

**NOVELTY**
- I ran three standard web searches: the Hirzebruch prize question with a Monster action trivial on homology; the minimal permutation and representation degrees of the Monster; and sporadic group actions on 24-manifolds with orbit or homology bounds. I worked from search-result summaries and did not open the papers.
- I did not find this exact packaged statement. NOT FOUND applies to the package only, since the ingredients are standard or weaker than known.
- Existence of the manifold is known, and the Monster action is open: https://arxiv.org/pdf/2103.11413 ; https://arxiv.org/pdf/2110.11022.pdf ; https://arxiv.org/pdf/1911.10534 ; https://darkwing.uoregon.edu/~botvinn/Kazaras11-22.html
- Minimal degrees of the Monster (97239461142009186000 points; complex dimension 196883): https://en.wikipedia.org/wiki/Monster_group . Minimal degrees for sporadic groups in general: https://www.cambridge.org/core/journals/lms-journal-of-computation-and-mathematics/article/minimal-degrees-of-faithful-representations-of-the-sporadic-simple-groups-and-their-covering-groups/390D46FF46C7775B32EFD3ECFB98C508
- Closest related work on simple group actions (homology spheres, not this statement): https://arxiv.org/pdf/1405.7220

Verdict: not worth keeping.
