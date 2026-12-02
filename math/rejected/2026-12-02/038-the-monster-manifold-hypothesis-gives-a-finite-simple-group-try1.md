# The Monster manifold hypothesis gives a finite simple group of Monster order with at least 72 Sylow 71-subgroups

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [038-the-monster-manifold-hypothesis-gives-a-finite-simple-group-try1.lean](038-the-monster-manifold-hypothesis-gives-a-finite-simple-group-try1.lean)

## Result
There is a finite simple group G whose order is 2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71. In G, the number of Sylow 71-subgroups is congruent to 1 mod 71 and is at least 72. So G has no normal Sylow 71-subgroup, and G is not abelian.

## How it follows from the hypothesis
1. Unpack the hypothesis. Its last conjunct gives a group G that acts faithfully and smoothly on the manifold M. G is finite, simple and has order `monsterOrder`.
2. 71 is prime, and both 71 and 2 divide `monsterOrder`. These are numeral checks.
3. By Sylow's theorem (`card_sylow_modEq_one`), the number n₇₁ of Sylow 71-subgroups satisfies n₇₁ ≡ 1 (mod 71).
4. Suppose n₇₁ < 72. Since n₇₁ mod 71 = 1, this forces n₇₁ = 1. So there is exactly one Sylow 71-subgroup P, and P is normal (`Sylow.normal_of_subsingleton`).
5. G is simple, so P = ⊥ or P = ⊤.
   - P = ⊥ is impossible because 71 divides |G| (`Sylow.ne_bot_of_dvd_card`).
   - If P = ⊤, then |G| = |P| = 71^n for some n (`IsPGroup.iff_card`). Then 2 divides 71^n, so 2 divides 71, which is false.
6. Therefore n₇₁ ≥ 72.

## Why the hypothesis is needed
Mathlib cannot build a finite simple group of this order, because that would mean constructing the Monster. Requiring simplicity rules out the easy groups of this order, such as cyclic groups and products like PSL(2,71) × cyclic. Within this framework, the Monster action in the hypothesis is the only source of such a group. The Sylow argument then turns the existence of that group into a concrete fact about its 71-local structure.

```lean
/-- A finite simple group of Monster order exists, and its Sylow 71-subgroups number
`1 mod 71` and at least `72`. -/
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧ Nat.card G = monsterOrder ∧
    Nat.card (Sylow 71 G) % 71 = 1 ∧ 72 ≤ Nat.card (Sylow 71 G)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English section adds two claims that the Lean `Result` does not state: "no normal Sylow 71-subgroup" and "G is not abelian." Both follow easily from `Result`, but the English still says more than the Lean, and the instructions say to answer NO when unsure. Separately, the title says the group comes from "the Monster manifold hypothesis." `Result` makes no reference to the hypothesis.
- **FROM_WILD.** The wild part of the hypothesis is the smooth, faithful Monster action on a 24-dimensional string manifold with Â = 1 and Â(M, TM) = 0. The proof never uses it. It takes only the group G from the last conjunct and ignores M, the string condition, the embedding, the genera, the faithfulness and the smoothness. So the hypothesis supplies nothing except "a finite simple group of Monster order exists." That is a known theorem: Griess built the Monster in 1982, and the Monster is the unique simple group of that order. Mathlib lacking a construction is a formalization gap, not a mathematical one. A finite simple group of Monster order would serve just as well, so the manifold part is decorative. The Sylow step is a standard exercise: a simple group whose order is not a prime power has no normal Sylow p-subgroup for any p dividing its order. So the result is a consequence of known mathematics, reached through an instance of the hypothesis.
- **NOVELTY.** Much more than this is known. In the Monster, a Sylow 71-subgroup has normalizer 71:35, a Frobenius group of order 2485. So n₇₁ = |M|/2485 exactly, which is far more than "≡ 1 mod 71 and ≥ 72." Search: "Monster group Sylow 71-subgroup normalizer 71:35 number of Sylow 71-subgroups." One arXiv paper (2010.01455) describes the normalizer as a direct product Z/71 × Z/35, which looks like a misstatement. It doesn't change the count. Sources:
  - [Verification of the conjugacy classes and character table of the Monster (arXiv 2412.12182)](https://arxiv.org/pdf/2412.12182)
  - [Yamaki, RIMS Kôkyûroku 1214](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1214-1.pdf)
  - [Abhyankar's Inertia Conjecture for some sporadic groups (arXiv 2010.01455)](https://arxiv.org/pdf/2010.01455)
  - [Maximal subgroups of sporadic groups](https://ar5iv.labs.arxiv.org/html/1701.02095)
- **Verdict.** Not worth keeping. The derivation is a textbook Sylow argument, and the only input it takes from the hypothesis is the existence of the Monster, which is already known.
