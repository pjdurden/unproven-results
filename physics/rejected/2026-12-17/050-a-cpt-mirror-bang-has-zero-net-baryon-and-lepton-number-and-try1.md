# A CPT-mirror Bang has zero net baryon and lepton number and is the entropy minimum of all history

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean](050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean)

## Result
Write B(τ) and L(τ) for the net baryon and lepton number densities, Σ_s q_s · n_s(τ). For every World that satisfies the hypothesis:
1. **B and L are odd in conformal time.** B(-τ) = -B(τ) and L(-τ) = -L(τ). A baryon excess on our side shows up as an equal antibaryon excess on the other side.
2. **Both net numbers are exactly zero at the Bang.** Whatever baryogenesis happened, the universe began at the Bang with no net baryon or lepton number.
3. **The Bang is the global entropy minimum.** S(0) ≤ S(τ) for every τ, on both sides of the Bang, including τ < 0. The second law alone gives this only for τ ≥ 0.

## How it follows from the hypothesis
1. The density clause of the hypothesis turns n_s(-τ) into n_{conj s}(τ). So B(-τ) = Σ_s q_s · n_{conj s}(τ).
2. The CPT fact q_{conj s} = -q_s rewrites each term as -(q_{conj s} · n_{conj s}(τ)). So B(-τ) = -Σ_s f(conj s), where f(s) = q_s · n_s(τ).
3. `conj` is an involution, so it is a permutation of the species. Reindexing the sum along it gives Σ_s f(conj s) = Σ_s f(s) = B(τ). Together, steps 1 to 3 give B(-τ) = -B(τ). The same argument with the lepton charge gives L(-τ) = -L(τ).
4. At τ = 0, step 3 gives B(0) = -B(0), so B(0) = 0. The same holds for L(0).
5. Either 0 ≤ τ or τ ≤ 0.
   - If 0 ≤ τ, the second law gives S(0) ≤ S(τ) directly.
   - If τ ≤ 0, the entropy clause gives S(τ) = S(-τ). Since -τ ≥ 0, the second law gives S(0) ≤ S(-τ).

## Why the hypothesis is needed
On its own, the World lets entropy do anything before the Bang, because the second law is only imposed for τ ≥ 0. Take the toy universe with S(τ) = τ. It obeys the second law on our side, but S(-1) = -1 < 0 = S(0). So the Bang is not the entropy minimum there, and Result fails.

The same goes for the charges. Without the density clause, nothing ties the pre-Bang abundances to the post-Bang ones, so nothing forces B or L to be odd or to vanish at τ = 0. Theorem `needs` gives the entropy counterexample.

```lean
/-- net density of an additive charge `q` (e.g. baryon or lepton number) at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, ((q s : ℚ) : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netCharge w w.baryon (-τ) = - netCharge w w.baryon τ) ∧
  (∀ τ : ℝ, netCharge w w.lepton (-τ) = - netCharge w w.lepton τ) ∧
  netCharge w w.baryon 0 = 0 ∧
  netCharge w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claims what Result says: B and L are odd in τ, both are zero at τ = 0, and S(0) ≤ S(τ) for all τ. Two small problems. The phrase "whatever baryogenesis happened" adds nothing Result doesn't already say. The English also cites a theorem `needs` that isn't in the Lean shown here, so I can't check that the counterexample exists. Neither changes what Result asserts, so I give it a YES.
- **From wild: no.** The hypothesis as formalised already contains the result:
  - **Entropy:** the hypothesis assumes S(−τ) = S(τ). With the second law on τ ≥ 0, S(0) being the global minimum is a one-line case split. This is a restatement of the assumption, not a consequence of physics.
  - **Charges:** the density clause n_s(−τ) = n_{conj s}(τ) is imposed by hand. With the field q(conj s) = −q(s) from the World, oddness follows by reindexing a sum over a permutation. That is standard algebra. "Odd at 0 implies zero at 0" is trivial.
  - **Scale factor:** the clause a(−τ) = −a(τ) is never used.
  - **Physics:** none of the real content of Boyle–Finn–Turok is used. That content is the analytic continuation across the Bang, choosing the vacuum by CPT, and the 4.8×10⁸ GeV right-handed-neutrino dark matter. The result is a symmetry definition written back out as a theorem.
- **Novelty: known.** The paper itself describes the pair as a universe–antiuniverse pair with exact CPT symmetry. That directly implies zero total baryon and lepton number across the pair and a baryon asymmetry that is odd in time. Boyle and Turok's later paper "Two-Sheeted Universe, Analyticity and the Arrow of Time" (arXiv:2109.06204) treats the reversed arrow of time on the other sheet, meaning entropy grows away from the Bang in both directions. My search didn't find a source that states S(0) ≤ S(τ) as a formula. But it is the textbook consequence of an even entropy function plus the second law, and it is the stated picture in that work.
- **Verdict:** not worth keeping. It is a tautological unpacking of the CPT-mirror definition and adds no physics.
- **Searches:** "Boyle Finn Turok CPT-symmetric universe entropy Big Bang baryon number antiuniverse".

Sources:
- [CPT-Symmetric Universe (arXiv:1803.08928)](https://arxiv.org/pdf/1803.08928)
- [Boyle, Finn, Turok, "The Big Bang, CPT, and neutrino dark matter" (arXiv:1803.08930)](https://arxiv.org/abs/1803.08930v2)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204v1)
- [PRL 121, 251301 (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [Physics World coverage](https://physicsworld.com/?p=76785)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
