# A CPT-mirror Bang has minimum entropy and zero net baryon and lepton charge

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-minimum-entropy-and-zero-net-baryon-an-try1.lean](050-a-cpt-mirror-bang-has-minimum-entropy-and-zero-net-baryon-an-try1.lean)

## Result
Assume the universe and its pre-Bang partner form a CPT-symmetric pair. Three things follow:
1. **The Bang is the global entropy minimum.** At every conformal time τ, on either side of the Bang, the entropy at τ = 0 is no larger than the entropy at τ. The World's second law only covers τ ≥ 0. This result therefore also gives a time's arrow on the pre-Bang side that points away from the Bang.
2. **Net baryon number is odd in conformal time.** Define net baryon number as B(τ) = Σ_s baryon(s)·n_s(τ). Then B(−τ) = −B(τ), so the pre-Bang branch carries the opposite baryon asymmetry to ours.
3. **The Bang carries no net charge.** Net baryon number and net lepton number are both exactly zero at τ = 0. Any matter excess seen today must have been generated after the Bang. It cannot be an initial condition.

## How it follows from the hypothesis
1. Fix a charge q with q(conj s) = −q(s). Baryon number and lepton number both qualify. Write Q(τ) = Σ_s q(s)·n_s(τ).
2. The density clause of the hypothesis rewrites each term of Q(−τ). This gives Q(−τ) = Σ_s q(s)·n_{conj s}(τ).
3. conj is an involution, so it is a bijection of the finite species set. Re-index the sum through conj and use conj∘conj = id. The sum becomes Σ_s q(conj s)·n_s(τ).
4. Since q(conj s) = −q(s), this equals −Q(τ). So Q is odd.
5. At τ = 0, oddness gives Q(0) = −Q(0), so Q(0) = 0. Applying this to baryon and lepton number gives part 3.
6. Entropy for τ ≥ 0: the second law on [0, ∞) gives S(0) ≤ S(τ).
7. Entropy for τ ≤ 0: the entropy clause gives S(τ) = S(−(−τ)) = S(−τ). Here −τ ≥ 0, so step 6 applies and S(0) ≤ S(τ).

## Why the hypothesis is needed
The World puts the second law only on τ ≥ 0 and leaves the pre-Bang branch unconstrained. Take a world whose entropy is S(τ) = τ. It is monotone, so it satisfies every World axiom. But S(−1) = −1 < 0 = S(0), so the Bang is not an entropy minimum. The same freedom would also allow a nonzero net baryon density at τ = 0. Only the CPT mirror relation between the two branches forces a charge-neutral Bang with minimum entropy.

```lean
/-- Net density of an additive charge `q` (e.g. baryon or lepton number) at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

/-- The Bang is the global entropy minimum, the net baryon number is odd in conformal time,
and the Bang carries zero net baryon and lepton number. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  netCharge w w.baryon 0 = 0 ∧
  netCharge w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, netCharge w w.baryon (-τ) = - netCharge w w.baryon τ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** The English text claims more than `Result` does. `Result` contains four statements: (i) S(0) ≤ S(τ) for all τ; (ii) net baryon number is 0 at τ=0; (iii) net lepton number is 0 at τ=0; (iv) net baryon number is odd in τ. The English matches these four but adds claims that are not in `Result`:
- **"Gives a time's arrow on the pre-Bang side that points away from the Bang."** `Result` only states a global minimum at τ=0, not monotonicity for τ<0. Monotonicity does follow from evenness plus `second_law`, but `Result` never states it.
- **"Any matter excess seen today must have been generated after the Bang. It cannot be an initial condition."** This is a physics claim about baryogenesis. `Result` contains nothing about dynamics, generation or initial conditions. A charge density of zero at a single instant says nothing about whether the asymmetry was "generated".
- **"Only the CPT mirror relation between the two branches forces a charge-neutral Bang with minimum entropy."** This necessity claim is false as stated. Any hypothesis that makes S even and Q odd gives the same result, for example a plain T-mirror with a C-odd charge convention, or simply "S even". The counterexample (S(τ)=τ) only shows that *some* extra assumption is needed, not that this particular one is.
- **"Lepton number is odd in τ"** is proved in the derivation but left out of `Result`. That is a harmless asymmetry, but it is another small mismatch.

**2. FROM_WILD: NO.** The result is a direct restatement of what the hypothesis already assumes:
- **Entropy:** the hypothesis *assumes* S(−τ) = S(τ). Combined with the World's own `second_law` on [0,∞), "the Bang is the global minimum" is a two-line corollary. The "time's arrow points away from the Bang on both sides" is put in by hand through the evenness clause; it is not derived from CPT physics.
- **Charges:** the density clause n_s(−τ) = n_{conj s}(τ), together with `baryon_conj`/`lepton_conj` (CPT facts that are World axioms, not part of the hypothesis), gives Q(−τ) = −Q(τ) by re-indexing a finite sum. Q(0)=0 is then the trivial fact that an odd function vanishes at 0.
- **The wild parts are never used:** the scale-factor clause a(−τ) = −a(τ) is unused. So are the actual BFT content (the unique CPT-invariant vacuum, analytic continuation through the Bang, the 4.8×10⁸ GeV right-handed-neutrino dark matter) and the neutrino and dark-matter labels.
- **Physics caveat:** the formalisation's charge-neutrality at τ=0 is an artefact of the encoding. In BFT, a=0 is a singular point where number densities are not defined in this naive sense. "Zero net baryon number at the Bang" therefore has no empirical content.

This is a special-case restatement: an "odd function vanishes at 0, even function with monotone right half has its minimum at 0" lemma dressed up in cosmology.

**3. NOVELTY: KNOWN.**
- Boyle, Finn and Turok (PRL 121, 251301, 2018) already describe the pre-Bang branch as the CPT image of ours, an anti-universe with the opposite baryon asymmetry. Opposite asymmetry on the other side is the defining feature of the proposal, not a consequence of it.
- Boyle and Turok (arXiv:2109.06204) say the picture provides a new explanation for why the thermodynamic arrow of time points away from the bang. I did not read that paper's entropy argument directly, but this matches the "entropy minimum at the Bang" part of `Result`.
- The general "two-headed time's arrow" with low entropy at the bounce point predates this work (Sakharov 1980; Carroll & Chen 2004). I cited those from memory and did not search for them this session.
- I found nothing new beyond the trivial Lean packaging.

**Verdict:** not worth keeping. The result is a symmetry tautology, the hypothesis is used only through clauses that directly encode the conclusion, and the content is already in the source paper.

Search: "Boyle Finn Turok CPT-symmetric universe arrow of time entropy minimum at bang baryon asymmetry mirror universe".

Sources:
- [CPT-Symmetric Universe (ADS, PRL 2018)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:1803.08928 (alphaxiv)](https://alphaxiv.org/abs/1803.08928)
- [Boyle & Turok, arXiv:2109.06204](https://arxiv.org/pdf/2109.06204v1)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [Baryon and time asymmetries of the universe, hep-ph/9505413](https://arxiv.org/pdf/hep-ph/9505413)
