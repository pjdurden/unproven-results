# Freeness of Gal(Q̄/Q^ab) implies every finite embedding problem over Q^ab has a surjective solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [031-freeness-of-gal-q-q-ab-implies-every-finite-embedding-proble-try2.lean](031-freeness-of-gal-q-q-ab-implies-every-finite-embedding-proble-try2.lean)

## Result
Assume Q^ab has infinitely many quadratic extensions. Formally, Gal(Q̄/Q^ab) has infinitely many continuous homomorphisms to Z/2. This is a known fact from Kummer theory, and it is only used to rule out free groups of finite rank.

Then every finite embedding problem for Gal(Q̄/Q^ab) has a surjective solution. Take finite groups H and Q, a surjection α : H → Q, and a continuous surjection φ : Gal(Q̄/Q^ab) → Q. Then there is a continuous surjection ψ : Gal(Q̄/Q^ab) → H with α ∘ ψ = φ.

In Galois terms: let M/Q^ab be Galois with group Q, and let H be any finite group with a surjection H → Q. Then M lies inside a Galois extension N/Q^ab with Gal(N/Q^ab) ≅ H, and restriction from N to M matches α. Taking Q = 1 gives the listed consequence, so this result is strictly stronger. It also covers every non-split extension and every non-abelian kernel.

## How it follows from the hypothesis
1. Freeness gives a generating map ι : X → G, where G = Gal(Q̄/Q^ab). Continuous homomorphisms G → H then correspond to finitely supported maps X → H.
2. **X is infinite.** Suppose X were finite. By the uniqueness part of freeness, sending χ to χ ∘ ι is injective on continuous characters G → Z/2. Its values lie in the finite set of all maps X → Z/2. That contradicts the premise that there are infinitely many characters (`X_infinite`).
3. The kernel of φ is an open subgroup. So S = {x : φ(ι x) ≠ 1} is finite, and its complement in X is infinite.
4. Choose an injection e from the finite group ker α into X \ S.
5. Define f : X → H as follows:
   - for x ∈ S, f(x) is some preimage of φ(ι x) under α;
   - on the image of e, f(e n) = n;
   - everywhere else, f(x) = 1.

   Then α(f x) = φ(ι x) for every x, and f has finite support.
6. Freeness gives a continuous ψ that extends f. Both α ∘ ψ and φ are continuous and agree on ι. Uniqueness, applied with target Q, gives α ∘ ψ = φ (`comp_open`, `hcomp`).
7. **ψ is onto.** Take h ∈ H and pick g with φ(g) = α(h). Then n = ψ(g)⁻¹h lies in ker α, and ψ(g · ι(e n)) = ψ(g)·n = h.

## Why the hypothesis is needed
Without the hypothesis, cohomological dimension 1 only gives weak solutions to embedding problems over Q^ab: lifts ψ that need not be onto. Whether every finite embedding problem over Q^ab has a surjective solution is open. The case Q = 1 already contains the open inverse Galois problem over Q^ab.

The argument needs the generators of a free group to be completely unconstrained, so that kernel elements can be placed on fresh generators. Projectivity alone is not enough: for G = Ẑ, the embedding problem Z/2 × Z/2 → Z/2 has no surjective solution. The Kummer premise is unconditionally true, so it adds no real strength. It only excludes free groups of finite rank, which Mathlib cannot rule out for G directly.

```lean
/-- Continuity of a homomorphism into a discrete group: all fibres are open. -/
def IsContHom {G H : Type} [Group G] [TopologicalSpace G] [Group H] (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- If `ℚ^ab` has infinitely many quadratic characters, then every finite embedding problem
for its absolute Galois group has a proper (surjective) continuous solution. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | IsContHom χ} →
  ∀ (H Q : Type) [Group H] [Group Q] [Finite H] [Finite Q] (α : H →* Q) (φ : GalQAb →* Q),
    Function.Surjective α → Function.Surjective φ → IsContHom φ →
    ∃ ψ : GalQAb →* H, IsContHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is the standard equivalent form of the hypothesis, not a new consequence of it.

- **Match.** The English matches the Lean `Result` exactly: if there are infinitely many continuous Z/2 characters, then every finite embedding problem for Gal(Q̄/Q^ab) has a surjective continuous solution. The added Kummer premise is unconditionally true and only rules out finite rank, as the write-up says.
- **From the wild part: no, because it is a restatement.** Iwasawa's criterion says a profinite group of countable rank is free (of countable rank) exactly when every finite embedding problem for it has a proper (surjective) solution. Gal(Q̄/Q^ab) has countable rank, so the Result is equivalent to the Hypothesis, not a consequence that goes beyond it. The literature routinely states the Shafarevich conjecture in exactly this form: every extension of Q^ab with group a quotient of a finite group G lies inside a G-extension.
- **The proof direction is the easy half.** Free implies properly solvable is the textbook step in Fried–Jarden, *Field Arithmetic*: put the kernel elements on fresh generators. The Lean proof does exactly that. The hard direction of Iwasawa's theorem (solvable implies free) is not used.
- **Overstated framing.** Calling the Result "strictly stronger" than the listed consequence is fair only relative to the case Q = 1. It is not stronger than the conjecture itself, which it is equivalent to.
- **Other remarks in the write-up.** The Ẑ counterexample and the remark about cohomological dimension 1 are correct, but they are standard background, not new content.

Search: one standard query on "Shafarevich conjecture Q^ab free profinite Iwasawa criterion every finite embedding problem solvable." Harbater's notes state both the criterion and the embedding-problem form of the conjecture; the Encyclopedia of Mathematics entry gives the conjecture as freeness of countable rank. A 2018 arXiv preprint claims a proof of the conjecture itself; I did not check it.

Sources:
- [Harbater, sc1.pdf](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Harbater, freegal.pdf](https://www2.math.upenn.edu/~harbater/freegal.pdf)
- [Encyclopedia of Mathematics: Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
- [arXiv math/0608584](https://arxiv.org/pdf/math/0608584)
- [Open Problems in the Theory of Ample Fields, arXiv 1106.1310](https://arxiv.org/pdf/1106.1310)
- [Profinite mapping class groups, arXiv 1812.05390](https://arxiv.org/pdf/1812.05390)
- [Wikipedia: Absolute Galois group](https://en.wikipedia.org/wiki/Absolute_Galois_group)
