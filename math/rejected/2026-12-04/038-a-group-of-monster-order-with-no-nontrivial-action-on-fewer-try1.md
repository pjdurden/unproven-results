# A group of Monster order with no nontrivial action on fewer than 71 points

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [038-a-group-of-monster-order-with-no-nontrivial-action-on-fewer-try1.lean](038-a-group-of-monster-order-with-no-nontrivial-action-on-fewer-try1.lean)

## Result
There is a finite group G of order exactly
2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71
such that for every n < 71, every action of G on a set of n points is trivial. Equivalently, every homomorphism G → S_n with n < 71 is the trivial one.

## How it follows from the hypothesis
1. The hypothesis gives a group G acting faithfully and smoothly on the manifold, with `IsMonster G`. So G is finite, simple, and has order `monsterOrder`.
2. Fix n < 71 and a homomorphism φ : G → Perm(Fin n). Its kernel is a normal subgroup. Since G is simple, the kernel is either trivial or all of G.
3. Suppose the kernel is trivial. Then φ is injective, so |G| divides |Perm(Fin n)| = n!.
4. 71 divides `monsterOrder`, because it is the last factor in the product that defines it. So the prime 71 divides n!, which forces 71 ≤ n. This contradicts n < 71.
5. So the kernel is all of G, and φ is trivial.

## Why the hypothesis is needed
The Result says that a group of this exact order exists with a strong rigidity property. Mathlib has no group of order `monsterOrder` that is known to be simple, or known to have no small permutation representations. The obvious groups of this order do not work:
- Abelian groups and solvable groups have subgroups of small prime index, such as 2, 3 or 17. Acting on the cosets of such a subgroup gives a nontrivial action on fewer than 71 points.
- To avoid this, one would have to build a group of exactly this order with no nontrivial action on fewer than 71 points. In practice that means building something like the Monster.

The hypothesis supplies that group directly. The argument above turns its simplicity and its order into the bound on actions.

```lean
/-- There is a finite group of the Monster's order admitting no nontrivial permutation
action on fewer than 71 points. -/
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = monsterOrder ∧
    ∀ (n : ℕ), n < 71 → ∀ φ : G →* Equiv.Perm (Fin n), φ = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says. "Every action of G on n points is trivial" is the same as "every homomorphism G → Perm(Fin n) equals 1". It claims nothing more.
- **Not from the wild part.** The proof only uses `IsMonster G`, meaning G is finite and simple with order `monsterOrder`. It never uses the manifold, the string structure, the genera, the smooth action or faithfulness. So the wild part (the Monster acting on a 24-dimensional string manifold) does no work. The fact actually used is that a simple group of this order exists. That is the existence of the Monster, a theorem of Griess (1982). The fact that Mathlib lacks the Monster is only a formalization gap, not a reason to rely on the hypothesis. The deduction is also trivial: G is simple, 71 divides |G|, so any non-trivial map into S_n is injective and forces 71 ≤ n.
- **Much weaker than what is known.** The smallest faithful permutation representation of the Monster has 97,239,461,142,009,186,000 points (≈9.7×10¹⁹), the cosets of 2.B. So the bound of 71 is far below the true value.
- **Verdict.** Not worth keeping. It is a special case of known group theory, and the hypothesis is only decoration.
- Search run: "Monster group minimal degree permutation representation 97239461142009186000". Sources:
  - [Monster group (Wikipedia)](https://en.wikipedia.org/wiki/Monster_group)
  - [ATLAS: Monster group M](https://brauer.maths.qmul.ac.uk/Atlas/spor/M)
  - [Wilson, New computations in the Monster](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/Msurvey2.pdf)
  - [Digital Finite Group Theory (arXiv 2611.03074)](https://arxiv.org/pdf/2611.03074)
  - [The minimal degree of permutation representations of finite groups (arXiv 1204.1668)](https://arxiv.org/pdf/1204.1668)
