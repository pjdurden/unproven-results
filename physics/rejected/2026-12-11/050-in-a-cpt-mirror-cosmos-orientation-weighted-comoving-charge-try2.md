# In a CPT-mirror cosmos, orientation-weighted comoving charge is even in conformal time

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-cosmos-orientation-weighted-comoving-charge-try2.lean](050-in-a-cpt-mirror-cosmos-orientation-weighted-comoving-charge-try2.lean)

## Result

Take any per-species charge q that is odd under particle-antiparticle conjugation, so that q(conj s) = -q(s). Baryon number, lepton number and helicity are examples. Define its comoving charge at conformal time τ as

Q(τ) = a(τ)³ · Σ_s q(s) n_s(τ),

where a(τ)³ is the signed comoving volume factor and n_s is the number density of species s. The Result is that Q is even: Q(-τ) = Q(τ) for every τ.

You might expect the antimatter universe before the Bang to carry the opposite charge, so that the two sides cancel. They do not. The net charge density does flip sign across the Bang. The odd scale factor also reverses the sign of the comoving volume. The two sign flips cancel, so the comoving charge at -τ equals the comoving charge at τ.

## How it follows from the hypothesis

1. **Reindex the sum (lemma `sum_mirror`).** The density part of the hypothesis gives n_s(-τ) = n_{conj s}(τ). So Σ q(s) n_s(-τ) = Σ q(s) n_{conj s}(τ).
2. Since conj is an involution, it is a permutation of the species. Reindexing the sum by it gives Σ q(conj s) n_s(τ).
3. Because q is C-odd, this equals -Σ q(s) n_s(τ). So the net charge density is an odd function of τ.
4. **Main theorem (`main`).** The scale-factor part of the hypothesis, a(-τ) = -a(τ), gives a(-τ)³ = -a(τ)³.
5. Multiplying steps 3 and 4 gives Q(-τ) = (-a(τ)³)(-Σ q n(τ)) = Q(τ).

## Why the hypothesis is needed

The counterexample world `wN` has two species, swapped by conj (s ↦ 1 - s), and a(τ) = τ. Only species 1 is present, with constant density 1. Nothing ties the densities before the Bang to those after it. For the C-odd charge q = (-1, +1), Q(τ) = τ³. Then Q(-1) = -1 but Q(1) = 1, so the Result fails.

This world keeps the odd scale factor but drops the density mirror, so the odd scale factor alone is not enough. Both the C part of the hypothesis (step 1) and the T/P part (step 4) are used.

```lean
/-- Comoving density of a per-species charge `q`, weighted by the signed comoving volume a(τ)^3. -/
def comovingCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  w.a τ ^ 3 * ∑ s, q s * w.density s τ

def Result (w : World) : Prop :=
  ∀ q : Fin w.n → ℝ, (∀ s, q (w.conj s) = - q s) →
    ∀ τ : ℝ, comovingCharge w q (-τ) = comovingCharge w q τ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English says what `Result` says: for every C-odd charge q and every τ, a(−τ)³·Σ q n(−τ) = a(τ)³·Σ q n(τ). The commentary goes a bit beyond the Lean shown, but doesn't change the claim. "You might expect cancellation" is framing. The counterexample `wN` isn't in the Lean provided; it is only argued in prose.

**From the wild part: no.** `Result` is just "an odd function times an odd function is even."
- The hypothesis states the two odd factors directly: a(−τ) = −a(τ), and n_s(−τ) = n_{conj s}(τ). Reindexing the second by the involution `conj` and using q(conj s) = −q(s) makes the charge density odd.
- So `Result` is a near-restatement of two of the hypothesis's three clauses, glued together by elementary algebra. Nothing physical or wild does the work.
- The quantity itself is contrived. Multiplying by the *signed* a³ is what produces the evenness. Physical comoving charge uses |a|³ or the metric volume a⁴ (√−g for g = a²η), and either of those gives an odd comoving charge. That is the physically expected "antiverse has opposite charge" statement. So the advertised surprise, "the two sides don't cancel," comes from a sign convention, not from physics.
- It says nothing about the hypothesis's real payoff: the 4.8×10⁸ GeV right-handed-neutrino dark matter, the vacuum selection, or the neutrino predictions.

**Novelty: known.** Boyle–Finn–Turok state explicitly that the scale factor is odd, a(−τ) = −a(τ), and that the pre-Bang branch is the CPT (antimatter) image. That the antiverse's charge densities are the negatives of ours is the core idea of their paper. The evenness of a signed-volume-weighted charge follows trivially and isn't worth reporting. I found no paper stating this exact product, but only because it's too trivial to publish. One search: "CPT-symmetric universe Boyle Turok scale factor odd conformal time … baryon number comoving."

**Verdict:** don't keep it.

Sources:
- [CPT-Symmetric Universe (arXiv:1803.08928)](https://arxiv.org/pdf/1803.08928)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
- [Comment to the CPT-symmetric Universe (arXiv:1902.07584)](https://arxiv.org/pdf/1902.07584)
- [arXiv:1803.08930](https://arxiv.org/pdf/1803.08930v1)
- [arXiv:2407.18225](https://arxiv.org/html/2407.18225v2)
- [core.ac.uk 334960649](https://core.ac.uk/download/334960649.pdf)
