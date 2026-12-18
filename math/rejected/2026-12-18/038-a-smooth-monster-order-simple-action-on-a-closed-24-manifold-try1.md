# A smooth Monster-order simple action on a closed 24-manifold has an orbit of at least 71 points

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [038-a-smooth-monster-order-simple-action-on-a-closed-24-manifold-try1.lean](038-a-smooth-monster-order-simple-action-on-a-closed-24-manifold-try1.lean)

## Result
There is a compact, connected, Hausdorff smooth 24-manifold M and a finite simple group G of order |𝕄| = 2^46·3^20·…·71 acting on M by smooth maps, such that:
- every proper subgroup of G has index at least 71, and
- some point of M has a G-orbit with at least 71 points.

## How it follows from the hypothesis
1. **Proper subgroups have index at least 71** (`index_ge`). Take a finite simple group G of order `monsterOrder` and a proper subgroup H.
   - The normal core of H is a normal subgroup contained in H. Since G is simple, the core is trivial or all of G. It cannot be all of G, because then H = G. So the core is trivial.
   - The normal core is the kernel of the permutation action `G → Perm(G/H)`. That kernel is trivial, so the map is injective.
   - So |G| divides |Perm(G/H)| = (index H)!.
   - 71 divides `monsterOrder`, so 71 divides (index H)!. Since 71 is prime, this gives 71 ≤ index H.
2. **Choosing a point that moves.** The hypothesis gives a manifold M and a Monster-order group G acting faithfully and smoothly on M. G is simple, so it is nontrivial; pick g ≠ 1. Because the action is faithful, g cannot fix every point, so g·p ≠ p for some p in M.
3. **The orbit of that point is large.** The stabilizer of p does not contain g, so it is a proper subgroup. The orbit of p is in bijection with G modulo the stabilizer, so its size is the stabilizer's index. By step 1, the orbit has at least 71 points.

## Why the hypothesis is needed
The result says a finite simple group of order `monsterOrder` exists. Building such a group means constructing the Monster, which Mathlib cannot do. On top of that, the result needs a closed connected smooth 24-manifold on which this group acts smoothly and moves some point. That is the open part of the hypothesis: the Monster acting on such a manifold by diffeomorphisms. The orbit bound uses that action being faithful (step 2) together with the simplicity argument (step 1).

```lean
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M)
    (G : Type) (_ : Group G) (_ : MulAction G M),
    Finite G ∧ IsSimpleGroup G ∧ Nat.card G = monsterOrder ∧
    (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
    (∀ H : Subgroup G, H ≠ ⊤ → 71 ≤ H.index) ∧
    ∃ p : M, 71 ≤ Nat.card (MulAction.orbit G p)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English summary says what `Result` says, and no more. `Result` asks for a compact, connected, Hausdorff smooth 24-manifold, a finite simple group of order `monsterOrder` acting by smooth maps, every proper subgroup having index at least 71, and a point whose orbit has at least 71 points.

**From wild: no. `Result` follows from known mathematics.**
- **The group exists.** A finite simple group of Monster order is the Monster itself, constructed by Griess in 1982. The hypothesis is only needed here because Mathlib can't construct the Monster. That is a gap in the library, not a reason the result depends on the conjecture.
- **The manifold and action exist.** By Greenberg's theorem, every finite group acts faithfully by conformal (so smooth) automorphisms on some closed connected Riemann surface Σ. Let the Monster act on Σ × T²² through the first factor. This is a closed, connected, smooth 24-manifold with a faithful smooth action, so some point moves.
- **The orbit bound is standard.** Index ≥ 71 for proper subgroups comes from the standard argument: G embeds in Sym(G/H), so 71 divides (index H)!. The orbit bound follows from the orbit–stabilizer theorem. This is a textbook exercise.
- **The wild content is never used.** The string condition, Â = 1 and the vanishing twisted Â-genus play no role. The proof uses the hypothesis only as a bundled way to get "the Monster exists and acts nontrivially and smoothly on some closed 24-manifold." It is a weak special case. The Monster acting on the specific Hirzebruch manifold, which is the actual open problem, is never used.

**Novelty: known.** The ingredients are Greenberg's theorem, the Monster's existence (Griess) and a standard group-theory exercise.

**Searches.** I ran one search on Greenberg's theorem (every finite group acts faithfully on a closed Riemann surface). The Griess construction and the group-theory argument are standard, so I didn't search for them.

**Verdict.** Don't keep it.

Sources:
- [Jones, A short proof of Greenberg's Theorem (arXiv:1908.06675)](https://arxiv.org/abs/1908.06675)
- [Southampton eprint of the same](https://eprints.soton.ac.uk/474845/)
- [MaRDI: Greenberg's theorem and equivalence problem on compact Riemann surfaces](https://portal.mardi4nfdi.de/wiki/Item:Q2504130)
