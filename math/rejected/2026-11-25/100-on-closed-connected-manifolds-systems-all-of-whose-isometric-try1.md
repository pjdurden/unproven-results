# On closed connected manifolds, systems all of whose isometric factors are minimal are dense

- Hypothesis: #100 Palis global finitude conjecture ([file](../../hypotheses/100-palis-global-finitude-conjecture.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [100-on-closed-connected-manifolds-systems-all-of-whose-isometric-try1.lean](100-on-closed-connected-manifolds-systems-all-of-whose-isometric-try1.lean)

## Result
Let M be a closed connected manifold and let r ≥ 1 (including ∞). Call a system "isometrically indecomposable" if, whenever a continuous map `pr` carries it to an isometry `g` of any metric space Y (so `pr ∘ f = g ∘ pr`), every forward `g`-orbit starting in `pr(M)` is dense in `pr(M)`. Then such systems are C^r dense among diffeomorphisms, among self-maps, and among vector fields, where for vector fields the factor is an isometric flow.

Some special cases:
- **g = id.** A dense set of systems has no nonconstant continuous conserved quantity.
- **g a rotation of the plane.** Every continuous eigenfunction with unimodular eigenvalue has values forming a single minimal set of that rotation.
- **Periodic point present.** Every isometric factor of such a system is a finite cycle, hence a point since M is connected.

Neither the statement nor its conclusion mentions attractors, basins or measure.

## How it follows from the hypothesis
1. The hypothesis gives a dense set of systems with finitely many attractors whose basins miss only a Lebesgue-null set. Null sets have empty interior, so the union of the basins is topologically dense (`null_dense`).
2. Fix an isometric factor. Write x ~ y if `pr y` lies in the closure of the forward orbit of `pr x`. Compactness of M gives each orbit a cluster point, and the isometry property turns this into recurrence of `pr x` (`hrec`).
3. Recurrence makes ~ symmetric. The isometry property makes it transitive.
4. If x is in the basin of A, then x ~ z for some z in A. The point with dense orbit in A is also equivalent to z. So each basin lies in a single class.
5. Classes are closed. Finitely many closed classes contain a dense set, so they cover M.
6. The complement of a class is a finite union of closed classes, so each class is clopen. Connectedness leaves only one class, which is minimality of the factor.
7. The same argument runs with time in ℕ and in the nonnegative reals. Density then passes to the larger set of systems.

## Why the hypothesis is needed
Steps 2 and 3 hold for every system, but without further input there can be uncountably many classes; the identity map is an example. Finiteness of the attractors, together with almost-everywhere coverage by their basins, is what turns closed classes into clopen ones. The perturbation that produces such a system comes only from the hypothesis, in every dimension and every smoothness r, and it must exclude all merely continuous factors at once.

```lean
/-- Every continuous factor of `f` that is an isometry of a metric space is minimal:
each forward orbit is dense in the image of the factor map. -/
def IsometricFactorsMinimal {M : Type} [TopologicalSpace M] (f : M → M) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (g : Y → Y) (pr : M → Y),
    Isometry g → Continuous pr → (∀ x, pr (f x) = g (pr x)) →
    ∀ x y : M, pr y ∈ closure (Set.range (fun m : ℕ => g^[m] (pr x)))

/-- Every continuous factor of `φ` that is an isometric flow on a metric space is minimal:
each forward orbit is dense in the image of the factor map. -/
def FlowIsometricFactorsMinimal {M : Type} [TopologicalSpace M] (φ : ℝ → M → M) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (g : ℝ → Y → Y) (pr : M → Y),
    (∀ t, Isometry (g t)) → (∀ s t y, g (s + t) y = g s (g t y)) →
    Continuous pr → (∀ t x, pr (φ t x) = g t (pr x)) →
    ∀ x y : M, pr y ∈ closure ((fun t : ℝ => g t (pr x)) '' Set.Ici (0 : ℝ))

/-- On closed connected manifolds, systems all of whose isometric factors are minimal are
`C^r` dense among diffeomorphisms, self-maps and vector fields. -/
def Result : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (modelWithCornersSelf ℝ (Eu n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] (r : ℕ∞), 1 ≤ r →
    (@Dense (DiffR n M r) (crTopology n M r)
      {f : DiffR n M r | IsometricFactorsMinimal (fun p : M => f p)}) ∧
    (@Dense (MapR n M r) (crMapTopology n M r)
      {f : MapR n M r | IsometricFactorsMinimal f.1}) ∧
    (@Dense (VecR n M r) (crVecTopology n M r)
      {X : VecR n M r | ∃ φ : ℝ → M → M,
        IsFlowOf n X.toField φ ∧ FlowIsometricFactorsMinimal φ})
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**MATCH.** The main paragraph agrees with Result: closed connected M, r ≥ 1 including ∞, diffeomorphisms, self-maps and vector fields, with forward orbits dense in pr(M). The g = id case and the planar rotation case also follow for maps.

The third special case overclaims. It says that if a periodic point is present, every isometric factor is "a finite cycle, hence a point since M is connected". "System" was defined to include vector fields, and for flows this is false:
- Take M = T² with the flow θ' = 1, s' = sin s.
- The closed orbit {s = π} attracts everything except the other closed orbit {s = 0}. The argument in steps 2–6 therefore makes every isometric factor minimal.
- The projection to θ is an isometric factor onto a rotating circle, which is neither a finite cycle nor a point.

So Result does not support that bullet as written; it must be restricted to maps. A flow with a periodic orbit has isometric factors that are a single periodic orbit (a circle or a point).

A lesser problem is the line "the perturbation … comes only from the hypothesis, in every dimension and every smoothness r". This is doubtful at r = 1, where C¹-generic closing and connecting-lemma tools exist. I did not confirm a published C¹ statement covering all three classes.

**FROM_WILD.** A useful reduction: the orbit closures of an isometry on the compact set pr(M) form a Hausdorff quotient. A non-minimal isometric factor therefore exists exactly when f has a nonconstant continuous invariant function. So Result is equivalent to this: systems with no nonconstant continuous first integral are C^r dense. The isometric-factor wording adds no strength over the g = id case, and the write-up hides this.

That statement is close to the density form of Thom's first-integral conjecture, with "nonconstant" replacing "not constant on any open set". In the sources found it is not known for merely continuous integrals with r ≥ 2:
- Thom's conjecture for C^r-generic vector fields, 1 ≤ r ≤ ∞, is presented as a conjecture.
- Peixoto needs C^k integrals with k ≥ d.
- Arxiv 0710.5021 handles only a restricted Lipschitz class, in the C¹ sense.
- Hurley (1986) handles C^n integrals of diffeomorphisms in dimension n, for each r.

The smooth results rest on Sard-type regularity, which does not cover merely continuous integrals. I found no elementary perturbation that gives C^r density. The proof uses both the finiteness of F and the almost-everywhere covering, and dropping either breaks it. I saw no modelling defect in the Lean definitions that makes Result cheap. The deduction is short (finitely many values on a dense set, plus connectedness), but the hypothesis is not decorative.

**NOVELTY.** I found no source deriving this from Palis's finitude conjecture, and none stating the isometric-factor formulation. The conclusion itself is essentially a known open conjecture, so present it as "Palis implies a dense version of Thom's conjecture". Related work in arXiv 1810.05085 connects first integrals to trivial centralizers.

The searches combined:
- C^r-generic first integrals with Thom, Peixoto, Mañé and Hurley
- centralizers and triviality of first integrals
- Palis finitude with first integrals, isometric factors or equicontinuous factors
- continuous first integrals with r ≥ 2

Limits: the two arXiv PDFs did not decode and the AMS page returned 403. Statements about those papers come from search summaries, not full text.

Sources:
- [On the first integral conjecture of René Thom](https://arxiv.org/pdf/0710.5021) ([HTML](https://arxiv.org/html/0710.5021))
- [Hurley, On the generic nonexistence of first integrals](https://www.ams.org/journals/proc/1986-098-01/S0002-9939-1986-0848891-7)
- [On the centralizer of vector fields: criteria of triviality and genericity results](https://arxiv.org/pdf/1810.05085)
- [A criterion for the triviality of the centralizer for vector fields](https://arxiv.org/pdf/1903.07065)
- [Palis, A global view of dynamics](https://www.numdam.org/item/AST_2000__261__335_0.pdf)
