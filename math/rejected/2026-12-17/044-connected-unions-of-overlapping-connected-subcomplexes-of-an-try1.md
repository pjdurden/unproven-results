# Connected unions of overlapping connected subcomplexes of an aspherical 2-complex are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [044-connected-unions-of-overlapping-connected-subcomplexes-of-an-try1.lean](044-connected-unions-of-overlapping-connected-subcomplexes-of-an-try1.lean)

## Result

Let C be a connected, aspherical CW complex with no cells above dimension 2. Take any family of connected subcomplexes F_i of C that all contain one common point x. If E is a subcomplex of C whose underlying set is the union of the F_i, then E is aspherical: π_n(E, y) is trivial for every n ≥ 2 and every basepoint y in E.

This makes no assumption about the homotopy groups of the pieces F_i or of their intersections. In general, gluing spaces along a shared point or a shared subspace can create new spherical classes (for example, two disks glued along their boundary circles give a 2-sphere). Here the union is forced to have no higher homotopy at all.

## How it follows from the hypothesis

1. Fix C, the family F, the common point x, and a subcomplex E with E = ⋃ F_i and x ∈ E.
2. E is nonempty because it contains x.
3. Every F_i is connected, so it is preconnected. All the F_i contain x, so the intersection ⋂ F_i is nonempty. A union of preconnected sets with a common point is preconnected. So ⋃ F_i is preconnected, and since it equals E, E is preconnected.
4. Steps 2 and 3 together show that E is connected.
5. E is a connected subcomplex of a connected aspherical CW complex of dimension at most 2. The hypothesis then says E is aspherical.
6. Converse (`reverse`): if Result holds, take a connected subcomplex E, pick a point x of E, and use the one-member family F = (E). The union of this family is E, so Result gives that E is aspherical. That is the Hypothesis.

## Why the hypothesis is needed

The only facts that Result assumes about E are topological: it is a subcomplex, and it is a union of connected pieces that share a point. Nothing about the pieces controls π_n of the union for n ≥ 2. Seifert–van Kampen only handles π_1, and higher homotopy groups of unions are not determined by the pieces. The only thing that rules out spherical classes in E is the asphericity of the ambient 2-complex C, passed down to E. That passing down is exactly Whitehead's claim. Step 6 shows that Result is equivalent to the Hypothesis, so proving Result without it would settle Whitehead's conjecture.

```lean
open Topology Topology.RelCWComplex

/-- In a connected aspherical CW complex of dimension at most 2, any subcomplex that is the
union of a family of connected subcomplexes sharing a common point is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ (ι : Type) (F : ι → Subcomplex C) (x : X),
      (∀ i, x ∈ (F i).carrier) →
      (∀ i, IsConnected (F i).carrier) →
      ∀ E : Subcomplex C, E.carrier = (⋃ i, (F i).carrier) → x ∈ E.carrier →
        IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is the Whitehead conjecture again, not a new result. I recommend dropping it.

- **MATCH.** The English describes exactly what the Lean Result states: C is connected, aspherical and has no cells above dimension 2; the subcomplexes F_i are connected and share a point x; E is a subcomplex whose set is ⋃ F_i, with x ∈ E; and the conclusion is that E is aspherical. The extra sentence about gluing two disks into a sphere is just commentary. One small point: if the family is empty, the union is empty, which contradicts x ∈ E, so that case is vacuous in both versions. They match.
- **FROM_WILD.** The extra assumptions in Result do only one thing: they make E connected. A union of connected sets that share a point is connected, which is basic point-set topology. After that, the Hypothesis is applied directly to E. The writeup's own step 6 shows that taking the one-member family F = (E) gives the Hypothesis back, so Result is just the Hypothesis in different words. Nothing new about higher homotopy groups comes out of it. It depends on the wild claim only because it is that claim, so this counts as a restatement and the answer is NO.
- **NOVELTY.** Result is equivalent to the conjecture itself, which is already well known. The standard equivalent forms are:
  - every subpresentation of an aspherical group presentation is aspherical;
  - every subspace of a finite aspherical space of height two is aspherical;
  - Howie's reduction of the conjecture to subcomplexes of contractible 2-complexes.

  My search turned up no source using the "union of connected subcomplexes" wording. That wording is cosmetic, though, so it doesn't make the result new.
- **Status.** Papers from 2015 and 2021 call the conjecture open. A preprint by Kawauchi claims a full proof, but I found nothing showing that proof has been accepted.

Sources:
- [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Whitehead conjecture (Wikiwand)](https://wikiwand.com/EN/Whitehead_conjecture)
- [ERA-AMS 1998 (EMIS)](https://www.maths.tcd.ie/EMIS/journals/ERA-AMS/1998-01-015/1998-01-015.tex.html)
- [ERA-AMS 1998 (EMIS mirror)](https://emis.univie.ac.at/journals/ERA-AMS/1998-01-015/1998-01-015.tex.html)
- [arXiv 1407.6283](https://arxiv.org/abs/1407.6283v3)
- [arXiv 1509.04837](https://arxiv.org/pdf/1509.04837)
- [arXiv 2105.00281](https://arxiv.org/pdf/2105.00281)
- [arXiv 1203.5348](https://arxiv.org/pdf/1203.5348)
- [OCAMI preprint 24-5 (Kawauchi)](https://www.omu.ac.jp/orp/ocami/assets/24-5.pdf)
