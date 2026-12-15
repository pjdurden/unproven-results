# A 24-dimensional string manifold of A-hat genus 1 tiled near almost every point by one disjoint copy per Monster element

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [038-a-24-dimensional-string-manifold-of-a-hat-genus-1-tiled-near-try1.lean](038-a-24-dimensional-string-manifold-of-a-hat-genus-1-tiled-near-try1.lean)

## Result

There is a closed connected smooth 24-dimensional string manifold M, with A-hat genus 1 and vanishing A-hat genus twisted by the tangent bundle, and a smooth action of the Monster group on M such that:

1. **Generic simple transitivity.** There is a dense open set U in M such that the orbit of every point p of U has exactly |Monster| points, about 8 · 10^53. Moreover, p has an open neighbourhood W whose translates gW, one for each Monster element g, are pairwise disjoint.
2. **Orbit gap.** Every point of M is either fixed by the whole Monster or has an orbit of at least 71 points. No orbit has between 2 and 70 points.

Part 1 is a rigidity statement. Two Monster elements that agree on any nonempty open piece of M, however small, are equal. Smooth maps in general have no such property. The hypothesis says only that each nontrivial element moves some point somewhere.

## How it follows from the hypothesis

1. Let g be a Monster element with g^n = 1, and let f be the given embedding of M in Euclidean space. Put h(x) = f(x) + f(gx) + ... + f(g^(n-1)x). Then h(gx) = h(x) (`sum_shift`, used in `fix_step`).
2. Let A be the interior of the fixed set of g, and let p be in the closure of A. In a chart at p, the function h - n f vanishes on the open set corresponding to A. Its derivative is continuous, so it vanishes at p, and therefore dh = n df at p.
3. The orthonormal frame shows that df is injective at p (`push_eq`, `exists_retraction`). So dh is injective at p, and the inverse function theorem makes h injective near p (`local_retract`).
4. Near p, h(gx) = h(x) now forces gx = x. So p lies in A, and A is both open and closed (`fix_step`).
5. M is connected, so if A is nonempty then g fixes all of M, and faithfulness gives g = 1 (`fix_all`). Hence the fixed set of each nontrivial element has empty interior.
6. The Monster is finite and M is a Baire space. The points with trivial stabilizer therefore contain a dense open set U (`free_dense`).
7. For p in U, the Hausdorff property separates p from each of its finitely many other translates. Intersecting the resulting neighbourhoods gives the tile W (`tiles`).
8. For the gap, the Monster acts on the orbit of p. By simplicity the kernel of this action is everything or trivial. In the first case p is fixed. In the second, |Monster| divides k!, where k is the orbit size. The prime 71 divides |Monster|, so k is at least 71 (`orbit_gap`).

The converse is also proved (`reverse`). The disjoint tiles recover faithfulness, so Result is exactly as strong as the hypothesis.

## Why the hypothesis is needed

The result asserts a Monster action on a string 24-manifold with genera 1 and 0, which is the open part of Hirzebruch's question. By `reverse`, any outright proof of Result would settle the hypothesis. The proof uses each part of the wild claim:

- Smoothness of the action and connectedness of M give the rigidity.
- Faithfulness and finiteness give the dense set of free orbits.
- Simplicity and the order of the Monster give the number 71.

```lean
/-- The translates of `W` by the elements of `G` are pairwise disjoint. -/
def IsTile (G : Type) [Group G] {M : Type} [MulAction G M] (W : Set M) : Prop :=
  ∀ g h : G, g ≠ h → Disjoint ((fun x : M => g • x) '' W) ((fun x : M => h • x) '' W)

/-- There is a closed connected smooth string 24-manifold with A-hat genus 1 and vanishing
twisted genus, with a smooth Monster action, such that on a dense open set every orbit has
exactly as many points as the Monster has elements and every point has a neighbourhood with
pairwise disjoint translates, while every orbit in the manifold is a single point or has at
least 71 points. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ahatGenus f v = 1 ∧
      ahatGenusTwisted f v = 0) ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧
      (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
      (∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
        Nat.card (MulAction.orbit G p) = monsterOrder ∧
        ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ IsTile G W) ∧
      (∀ p : M, (∀ g : G, g • p = p) ∨ 71 ≤ Nat.card (MulAction.orbit G p))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: do not keep.** The result is a restatement of the hypothesis plus textbook facts. A November 2026 preprint also reports that the hypothesis is false.

**1. MATCH**
- Both numbered claims agree with the Lean: the dense open set with orbits of size |Monster| and disjoint translates, and the orbit gap of 1 or at least 71.
- The "rigidity" sentence is not a separate clause in Result, but it follows at once. An open piece meets U, and stabilizers there are trivial.
- The title's "almost every point" is loose. Result gives a dense open set and says nothing about measure.
- The commentary calling the Monster action "the open part" of Hirzebruch's question appears to be out of date (see 2).

**2. FROM_WILD**
- **Reported false:** Kyle Gettig, "On p-Group Actions and Index Divisibilities" (arXiv 2611.28449, 21 Nov 2026), Corollary 4.4. It says no closed connected 24-dimensional spin manifold with Â(M) = 1 and Â(M, T_C M) = 0 admits a nontrivial smooth Monster action.
  - String implies spin, so this covers the hypothesis. If the corollary is right, Hypothesis is false. Result is then false too, because the author proves the two equivalent, and the implication is vacuous.
  - The argument uses the Sylow 13-subgroup 13^(1+2). A faithful real representation of it needs dimension at least 26 > 24, so it has no stationary point on M.
  - A congruence then gives Â(M, T_C M) ≡ 24·Â(M) ≡ 11 (mod 13), which contradicts 0.
  - Caveat: this is a v1 preprint and I found no sign of peer review. I read it through an automated summary of the HTML version. The final steps look consistent, but I did not check the main congruence theorem.
- **Restatement even if the preprint is wrong:** by the author's own `reverse`, Result is equivalent to Hypothesis. The manifold, string condition and genera are copied over unchanged.
- **The added content is generic:**
  - Part 1 holds for any finite group acting smoothly and faithfully on a connected manifold.
  - Part 2 holds for any action of a finite simple group whose order is divisible by 71, on any set.
  - Neither part uses dimension 24, the string condition, Â = 1 or the vanishing twisted genus. The claim that the proof "uses each part of the wild claim" is therefore wrong.

**3. NOVELTY**
- I did not find this exact packaged statement in print. I mark it KNOWN because each added ingredient is standard.
- **Part 1** is the principal orbit type theorem for a finite group, plus the standard fact that a faithful action on a connected manifold has trivial principal isotropy. A search excerpt of arXiv 1901.11127 gives the same generic freeness criterion, but I could not open the paper to confirm the wording.
- **Part 2** is far weaker than what is known. The smallest faithful permutation representation of the Monster has degree 97,239,461,142,009,186,000. Every orbit that is not a fixed point therefore has at least about 9.7 · 10^19 points, not 71.

**Searches**
- Hirzebruch prize question with a Monster action
- generic freeness, principal orbits and Newman's theorem
- minimal permutation degree of the Monster
- Monster orbits on 24-manifolds
- the Gettig paper by title

**URLs**
- [Gettig, abstract](https://arxiv.org/abs/2611.28449)
- [Gettig, HTML](https://arxiv.org/html/2611.28449v1)
- [Principal orbit type theorem](https://en.wikipedia.org/wiki/Principal_orbit_type_theorem)
- [Smoothing finite group actions on three-manifolds](https://arxiv.org/pdf/1901.11127)
- [Monster group](https://en.wikipedia.org/wiki/Monster_group)
- [The Ando-Hopkins-Rezk orientation is surjective](https://arxiv.org/pdf/1911.10534)
- [On characteristic numbers of 24 dimensional string manifolds](https://arxiv.org/pdf/2103.11413)
