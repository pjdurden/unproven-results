# A CPT-mirror Big Bang forces zero net baryon and lepton number at the Bang, and makes the Bang the lowest-entropy moment

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [050-a-cpt-mirror-big-bang-forces-zero-net-baryon-and-lepton-numb-try1.lean](050-a-cpt-mirror-big-bang-forces-zero-net-baryon-and-lepton-numb-try1.lean)

## Result
Take any world in which the Bang is a CPT mirror. For a charge q, define the net charge density as Q(τ) = Σ_s q(s)·n_s(τ), summed over all species. Then:
1. The net baryon density is an odd function of conformal time. Before the Bang the universe has exactly the opposite baryon asymmetry to ours, whatever the individual species abundances are.
2. The net baryon density and the net lepton density are both exactly zero at the Bang.
3. The Bang is the global minimum of entropy over all of cosmic history, before and after.
4. Before the Bang, entropy falls as conformal time increases. Measured in our time coordinate, the arrow of time there runs backward.

## How it follows from the hypothesis
1. **Reindexing lemma (`sum_conj`).** Charge conjugation `conj` is an involution, so it permutes the species. Reindexing a finite sum by it leaves the sum unchanged.
2. **Each term flips sign under the mirror (`charge_odd`).** The mirror condition says n_s(-τ) = n_{conj s}(τ). Together with q(conj s) = -q(s), this turns each term q(s)·n_s(-τ) into -q(conj s)·n_{conj s}(τ).
3. **The whole sum is odd.** Pull the minus sign out of the sum and reindex with step 1. This gives Q(-τ) = -Q(τ). With q = baryon number, this is Result part 1.
4. **Zero at the Bang (`charge_zero`).** At τ = 0, step 3 gives Q(0) = -Q(0), so Q(0) = 0. Applying this to baryon number and to lepton number gives Result part 2.
5. **Entropy minimum (`entropy_min`).** Split into the cases 0 ≤ τ and τ ≤ 0. If 0 ≤ τ, the second law on our side gives S(0) ≤ S(τ). If τ ≤ 0, the mirror gives S(τ) = S(-τ), and since -τ ≥ 0 the second law gives S(0) ≤ S(-τ).
6. **Reversed arrow (`entropy_anti`).** Take a ≤ b ≤ 0. Then 0 ≤ -b ≤ -a, so the second law gives S(-b) ≤ S(-a). The mirror turns this into S(b) ≤ S(a).

## Why the hypothesis is needed
The World structure says nothing about times before the Bang. The second law holds only for τ ≥ 0, and densities before the Bang are unconstrained.

The counterexample `wNeed` is the symmetric toy world with entropy S(τ) = τ. It obeys the second law on our side, but S(-1) = -1 < 0 = S(0). So the Bang is not the entropy minimum there, and Result fails.

Without the C part of the mirror, nothing ties the matter content before the Bang to the antiparticles after it. Without that link, neither the odd baryon profile nor the zero net charges at the Bang follow.

```lean
/-- Net density of an additive charge `q` (e.g. baryon or lepton number) at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netCharge w w.baryon (-τ) = - netCharge w w.baryon τ) ∧
  netCharge w w.baryon 0 = 0 ∧
  netCharge w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The four English claims line up one-to-one with the five conjuncts of `Result`:
  - Claim 1, odd baryon density, is conjunct 1.
  - Claim 2, zero net baryon and lepton density at τ=0, is conjuncts 2 and 3.
  - Claim 3, global entropy minimum at τ=0, is conjunct 4.
  - Claim 4, entropy falling as τ rises before the Bang, is conjunct 5 (`AntitoneOn` on `Iic 0`).

  The English adds nothing beyond `Result`. "Whatever the individual species abundances are" is harmless, because the sum identity holds for any densities.
- **FROM_WILD: NO.** Every part of `Result` is a direct consequence of the symmetry conditions that `Hypothesis` writes in, with no physics added:
  - **Charge parts.** CPT already flips baryon and lepton number (`baryon_conj`, `lepton_conj`), and the C-part of `Hypothesis` sets n_s(−τ) = n_{conj s}(τ). Reindexing a sum over the involution `conj` then gives an odd function Q(−τ) = −Q(τ). Any odd function is zero at 0, so Q(0) = 0. This is elementary algebra on a symmetry put in by hand.
  - **Entropy parts.** `Hypothesis` sets S(−τ) = S(τ), and the World structure has S monotone on [0, ∞). Those two facts alone give "minimum at 0" and "antitone on (−∞, 0]". The third conjunct of `Hypothesis` is simply "the arrow of time reverses" written as a formula, so parts 3–4 restate it.
  - **What the proof never touches.** The scale-factor conjunct (a odd) is never used. Neither is the actual wild content: a CPT-invariant vacuum state with analytic continuation through a = 0, and the 4.8e8 GeV right-handed-neutrino dark matter.
  - **Physical problem.** "Net charge exactly zero at the Bang" is only meaningful if the number densities are finite at τ = 0. In a radiation-dominated FLRW model with a(0) = 0, the physical densities diverge there. The result holds in this model only because the World structure lets `density` take any real-valued function. So it is an artefact of the model, not a prediction.
  - **The `wNeed` argument.** It only shows that the encoded symmetry is needed for its own consequences. That is circular, not evidence that anything non-trivial is being derived.
- **NOVELTY: KNOWN.** These consequences are stated in the source papers themselves:
  - The pre-Bang universe is the CPT image of ours and carries an antimatter excess that mirrors our matter excess, which is the opposite baryon asymmetry.
  - Entropy increases with distance from the Bang.
  - The scale factor is odd under reflection through the Bang.

  Search used: "Boyle Finn Turok CPT-symmetric universe entropy increases away from Bang both directions antimatter before big bang".

  Sources: [arXiv:1803.08928](https://arxiv.org/pdf/1803.08928), [arXiv:1803.08930 (companion paper)](https://arxiv.org/abs/1803.08930v2), [arXiv:2109.06204](https://arxiv.org/pdf/2109.06204v1), [Physics World coverage](https://physicsworld.com/a/our-universe-has-antimatter-partner-on-the-other-side), [PIRSA talk](https://pirsa.org/18040100).
- **Verdict: not worth keeping.** The result is a tautological unpacking of the encoded symmetry and is already in the source paper.
