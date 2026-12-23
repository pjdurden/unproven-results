# A CPT-mirror universe has zero net baryon and lepton number at the Bang, minimum entropy there, and no other singular instant

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [050-a-cpt-mirror-universe-has-zero-net-baryon-and-lepton-number-try1.lean](050-a-cpt-mirror-universe-has-zero-net-baryon-and-lepton-number-try1.lean)

## Result
Suppose the universe is a CPT-symmetric pair. Then four things hold:
1. **Opposite charges.** The net baryon number density B(τ) = Σ_s B_s n_s(τ) is an odd function of conformal time. The same holds for the net lepton number density L(τ). So the pre-Bang universe carries the exact opposite of our matter–antimatter asymmetry at every mirrored instant.
2. **Neutral Bang.** At the Bang itself, B(0) = 0 and L(0) = 0.
3. **Entropy minimum.** The Bang is a global minimum of entropy over all conformal time: S(0) ≤ S(τ) for every τ, including τ < 0. In both branches, time's arrow points away from the Bang.
4. **No other singularity.** The scale factor vanishes only at τ = 0. Nothing else, before or after the Bang, is a crunch or a bounce.

## How it follows from the hypothesis
1. The species map `conj` is an involution, so it is a bijection of the species labels.
2. Take any charge q that flips sign under conjugation (baryon or lepton number). The hypothesis gives n_s(-τ) = n_{conj s}(τ). So Q(-τ) = Σ_s q_s n_{conj s}(τ). Reindexing this sum along the bijection `conj` and using q_{conj s} = -q_s gives Q(-τ) = -Q(τ).
3. At τ = 0, oddness says Q(0) = -Q(0), so Q(0) = 0.
4. Entropy: for τ ≥ 0, the second law gives S(0) ≤ S(τ). For τ ≤ 0, mirror symmetry gives S(τ) = S(-τ), and -τ ≥ 0, so the second law again gives S(0) ≤ S(-τ).
5. Scale factor: for τ > 0 we have a(τ) > 0 by assumption. For τ < 0, oddness gives a(τ) = -a(-τ) < 0. So the only zero is the Bang, where a(0) = 0.

## Why the hypothesis is needed
The World structure imposes the second law only for τ ≥ 0. Take a world whose entropy is S(τ) = τ. It satisfies every World axiom, but S(-1) = -1 < 0 = S(0), so the Bang is not an entropy minimum and Result fails. Without the mirror there is also nothing tying the charge densities on the two sides together, and no reason for a to be nonzero when τ < 0.

```lean
/-- net density of a species charge q (e.g. baryon or lepton number) at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netCharge w w.baryon (-τ) = - netCharge w w.baryon τ) ∧
  netCharge w w.baryon 0 = 0 ∧
  (∀ τ : ℝ, netCharge w w.lepton (-τ) = - netCharge w w.lepton τ) ∧
  netCharge w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  (∀ τ : ℝ, w.a τ = 0 ↔ τ = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** Most of the English lines up with `Result`: B and L are odd in τ, B(0) = L(0) = 0, entropy is lowest at τ = 0, and a = 0 only at τ = 0. But the English claims more than that in two places.
- "In both branches, time's arrow points away from the Bang." `Result` only says S(0) ≤ S(τ) for every τ. That is a global minimum, not entropy rising steadily away from the Bang on both sides. The stronger statement would follow from the hypothesis, but `Result` does not state it.
- "Nothing else… is a crunch or a bounce" and the title's "no other singular instant." `Result` only says a(τ) ≠ 0 for τ ≠ 0. Nothing in it covers curvature singularities, a(τ) blowing up, or bounces where a reaches a minimum without hitting zero. Calling this "no other singularity" goes beyond the formal statement.
Given the instruction to answer NO when unsure, MATCH is NO.

**FROM_WILD.** The hypothesis in Lean is mostly just the result written out in advance.
- It writes density_s(−τ) = density_{conj s}(τ) in directly. Getting odd net B and L from that takes one reindexing over the involution `conj` plus the sign-flip fields already in `World`. Q(0) = 0 then follows because the function is odd.
- The entropy minimum is the assumed even symmetry of S plus the second law, which `World` already imposes for τ ≥ 0.
- "a vanishes only at 0" is the assumed oddness of a plus `a_pos`. That is just the conditions combined, not a physical consequence.
- None of the distinctive physics in Boyle–Finn–Turok is used. There is no Weyl/conformal continuation, no CPT-invariant vacuum selection, no stable right-handed-neutrino dark matter, and the 4.8×10⁸ GeV mass never appears. Any time-reflection-symmetric cosmology with a C-swap would give the same result, so the wild part does no work.

**NOVELTY.** The model already contains all of this.
- BFT's own letter extends a(τ) ∝ τ across the Bang with the time-reversal isometry τ → −τ. That gives an odd a, and a ≠ 0 away from the Bang in the radiation era.
- The pre-Bang branch is defined as the CPT image (the "anti-universe"). Opposite baryon and lepton asymmetries at mirrored times are the point of the proposal, so net charge at the Bang being zero follows immediately.
- Boyle & Turok (2021) argue explicitly that the thermodynamic arrow of time points away from the Bang in both directions.
- I ran one search: "Boyle Finn Turok CPT-symmetric universe scale factor odd conformal time antimatter entropy minimum Big Bang". It did not turn up the exact entropy-minimum argument quoted, but the content matches what is in the papers below. Volovik also discusses the sign change of a across the Bang.

**Verdict:** not worth keeping. It is a tautological repackaging of the formalized symmetry assumption.

Sources:
- [CPT-Symmetric Universe (arXiv:1803.08928)](https://arxiv.org/pdf/1803.08928)
- [The Big Bang, CPT, and neutrino dark matter (arXiv:1803.08930)](https://arxiv.org/abs/1803.08930v2)
- [Boyle & Turok 2021 (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204v1)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
- [Physics World coverage](https://physicsworld.com/a/our-universe-has-antimatter-partner-on-the-other-side-of-the-big-bang-say-physicists/)
