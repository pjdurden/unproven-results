# Monster symmetry forces every non-fixed orbit on a Hirzebruch manifold to have at least 71 points

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [038-monster-symmetry-forces-every-non-fixed-orbit-on-a-hirzebruc-try2.lean](038-monster-symmetry-forces-every-non-fixed-orbit-on-a-hirzebruc-try2.lean)

## Result
There is a closed, connected, smooth 24-dimensional string manifold M with these properties:
- Â(M) = 1 and Â(M, TM) = 0. Both are computed by Chern–Weil from a smooth injective map into Euclidean space and an oriented orthonormal frame.
- A nontrivial finite group G acts faithfully on M by smooth diffeomorphisms.
- Every point of M is either fixed by all of G or has a G-orbit of at least 71 points.

So the action has a sharp gap: no orbit has between 2 and 70 points.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives the manifold M with its string structure and genus data. It also gives a group G with |G| = monsterOrder that is finite and simple and acts faithfully and smoothly on M. A simple group is nontrivial by definition.
2. Fix a point x that some g in G moves. Look at G acting on the finite orbit O = G·x. This gives a homomorphism ρ : G → Perm(O).
3. The kernel of ρ is a normal subgroup. Because G is simple, the kernel is either trivial or all of G.
4. The kernel cannot be all of G. Then g would act trivially on O, so g·x = x, which contradicts the choice of x.
5. So ρ is injective, and Lagrange's theorem gives that |G| divides |Perm(O)| = |O|!.
6. The number 71 is prime and divides monsterOrder, so 71 divides |O|!. A prime p divides n! only if p ≤ n, so |O| ≥ 71.

## Why the hypothesis is needed
Without the hypothesis, nothing gives a Hirzebruch manifold a nontrivial finite symmetry group with this orbit gap. The simplest source would be a nontrivial smooth action of ℤ/p for a prime p ≥ 71, and no such action is known on any manifold with these invariants. The bound 71 comes entirely from the Monster. Its simplicity forces the action on each orbit to be faithful, and the largest prime factor of its order gives the lower bound. Mathlib also cannot build any closed string 24-manifold with Â = 1, so the result cannot be proved outright.

```lean
/-- A closed connected smooth string 24-manifold with A-hat genus 1 and vanishing twisted
A-hat genus, with a faithful smooth action of a nontrivial finite group in which every point
is either fixed by the whole group or has an orbit of at least 71 points. -/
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
      Finite G ∧ Nontrivial G ∧ FaithfulSMul G M ∧
      (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
      ∀ x : M, (∀ g : G, g • x = x) ∨ 71 ≤ Nat.card (MulAction.orbit G x)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English "Result" section says what the Lean `Result` says, and nothing more:
  - a closed, connected, smooth string 24-manifold;
  - Â = 1 and twisted Â = 0, both computed by Chern–Weil from a smooth injective map and an oriented frame;
  - a faithful, smooth action of a finite, nontrivial group G;
  - every point is either fixed by all of G or has an orbit of at least 71 points.

  The headline "Monster symmetry forces…" is framing; `Result` never mentions the Monster. The section "Why the hypothesis is needed" makes extra claims, for example that no smooth action of ℤ/p with p ≥ 71 is known on such a manifold. These are not part of `Result`, and I did not verify them.
- **FROM_WILD.** `Result` is the hypothesis with information thrown away. The only step is a textbook fact: if a simple group G acts on an orbit that is not a single point, it acts on that orbit faithfully, so |G| divides |O|!. Since 71 divides |Monster|, every such orbit has at least 71 points. The wild part (the Monster acting on M) is used, but only to pass to a weaker existence statement. That makes `Result` essentially a special case or corollary of `Hypothesis`. It is not a new consequence.
  - **What `Result` says after the group theory:** some Hirzebruch manifold carries some non-trivial smooth finite group action with large orbits. A smooth action of ℤ/p for any prime p ≥ 71 would already give that. So `Result` is far weaker than the Monster claim. It may be open in its own right. A free action is ruled out, because Â is multiplicative under finite covers and Â = 1 is not divisible by p. Non-free actions are not obviously excluded. Even so, the deduction contributes nothing beyond "a Monster action exists, so forget most of it."
  - **A side point on the Lean model.** `integrateForm` is a Bochner integral over `comap f` of Hausdorff measure, and the frame does not have to be continuous. If the integrand is not integrable, the integral is 0. So "twisted Â = 0" could be satisfied vacuously, which weakens the genus conditions. This affects `Hypothesis` and `Result` equally, so it does not change the verdict.
- **NOVELTY.** Searching for Hirzebruch's prize question, Monster actions, ℤ/p actions and Â-genus constraints turned up only what is already known:
  - Hopkins and Mahowald showed such manifolds exist.
  - Milivojević gives a rational-surgery construction.
  - The Monster action is still open.

  I found nothing on ℤ/p actions with orbit gaps on Hirzebruch manifolds. The deduction itself (a simple group of order divisible by p has all non-trivial orbits of size at least p) is standard group theory.
  - https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf
  - https://arxiv.org/pdf/1911.10534
  - https://darkwing.uoregon.edu/~botvinn/Kazaras11-22.html
