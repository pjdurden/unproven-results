# A CPT-mirror Bang has zero net baryon, lepton and helicity density and minimal entropy

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-baryon-lepton-and-helicity-de-try3.lean](050-a-cpt-mirror-bang-has-zero-net-baryon-lepton-and-helicity-de-try3.lean)

## Result
Write the net density of a charge q at conformal time τ as Q(τ) = Σ_s q(s)·n_s(τ), summed over species. Take q to be baryon number B, lepton number L or helicity h. In every CPT-mirror world:

1. The net baryon, lepton and helicity densities are odd under reflection through the Bang: Q(−τ) = −Q(τ). A baryon excess at time τ on our side comes with an equal antibaryon excess at time −τ on the other side. The same holds for lepton number and for handedness.
2. At the Bang itself, all three net densities are exactly zero. Any baryon or lepton asymmetry, and any net chirality, must therefore arise after the Bang.
3. The second law is assumed only on our side. Even so, the Bang turns out to be the minimum of entropy over the whole two-sided history (S(0) ≤ S(τ) for every real τ). On the pre-Bang side entropy is antitone, so time's arrow points back toward the Bang.

## How it follows from the hypothesis
1. **Relabelling.** By the density clause, Q(−τ) = Σ_s q(s)·n_{conj s}(τ). The map conj is an involution, so it is a permutation of the species. Re-indexing the finite sum by it gives Σ_s q(conj s)·n_s(τ).
2. **C-odd charges.** By the CPT fields of World, B, L and h each change sign under conj. So the sum equals −Σ_s q(s)·n_s(τ) = −Q(τ). This holds for any charge that flips sign under conj.
3. **At the Bang.** Setting τ = 0 gives Q(0) = −Q(0), so Q(0) = 0. This is applied to B, L and h after casting them to ℝ.
4. **Entropy for τ ≥ 0.** The second law on [0, ∞) gives S(0) ≤ S(τ).
5. **Entropy for τ ≤ 0.** The entropy clause gives S(τ) = S(−τ), and step 4 applies at −τ. So S(0) ≤ S(τ) for every τ.
6. **Reversed arrow.** For x ≤ y ≤ 0, write S(x) = S(−x) and S(y) = S(−y). Since 0 ≤ −y ≤ −x, the second law gives S(y) ≤ S(x). So entropy is antitone on (−∞, 0].

## Why the hypothesis is needed
Without the mirror conditions, nothing ties the pre-Bang branch to ours, because the World structure puts the second law only on τ ≥ 0.

The Lean witness `wArrow` proves this for the entropy part. It is the toy universe `wSym` with entropy S(τ) = τ. That entropy is monotone on [0, ∞), so it is a valid World. But S(−1) = −1 < 0 = S(0), so the Bang is not an entropy minimum and Result fails.

The baryon, lepton and helicity parts depend on the density clause and on the CPT fields of World. Those parts are not proved necessary in Lean here: `needs` only breaks the entropy part.

```lean
/-- Net density of a species charge `q` at conformal time `τ`. -/
def netDensity (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netDensity w (fun s => (w.baryon s : ℝ)) (-τ)
      = - netDensity w (fun s => (w.baryon s : ℝ)) τ) ∧
  (∀ τ : ℝ, netDensity w (fun s => (w.lepton s : ℝ)) (-τ)
      = - netDensity w (fun s => (w.lepton s : ℝ)) τ) ∧
  (∀ τ : ℝ, netDensity w (fun s => (w.helicity s : ℝ)) (-τ)
      = - netDensity w (fun s => (w.helicity s : ℝ)) τ) ∧
  netDensity w (fun s => (w.baryon s : ℝ)) 0 = 0 ∧
  netDensity w (fun s => (w.lepton s : ℝ)) 0 = 0 ∧
  netDensity w (fun s => (w.helicity s : ℝ)) 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Items 1–3 of the English line up one-to-one with the eight conjuncts of Result: the three densities are odd under τ ↦ −τ, all three vanish at τ = 0, S(0) ≤ S(τ) for every real τ, and S is antitone on (−∞, 0]. Two parts of the English are interpretation rather than theorem content: "any asymmetry must arise after the Bang" and "time's arrow points back toward the Bang". These are glosses on the stated conjuncts and add no new claim. The "Why the hypothesis is needed" section cites `wArrow` and `needs`, which are not in the supplied Lean. The text says plainly that they only break the entropy part, so it does not overclaim.
- **FROM_WILD: NO.** Result is the Hypothesis restated with a trivial step in between.
  - The density clause is already "the state at −τ is the C-image of the state at τ". Re-indexing a finite sum by the involution `conj` (a permutation) and using the C-odd fields `baryon_conj`, `lepton_conj` and `helicity_conj` gives Q(−τ) = −Q(τ). That holds for any charge that flips sign under conj.
  - Q(0) = 0 is just x = −x ⇒ x = 0.
  - The entropy minimum and the antitone pre-Bang branch follow immediately from assuming S is even plus the modelling assumption `second_law` on τ ≥ 0.
  - None of the wild physics is used. There is no CPT-selected vacuum, no analytic extension through the Bang, and nothing about the 4.8×10⁸ GeV sterile neutrino or the neutrino-sector predictions. The scale-factor clause and the `isNeutrino`/`isDarkMatter` labels are never touched.
  - The "mirror" content goes in as an assumption and comes out as the theorem. This is the special-case/restatement situation.
- **NOVELTY: KNOWN.**
  - Boyle–Finn–Turok (2018) state outright that the post-bang universe is the CPT image of the pre-bang one. They also say the thermodynamic arrow of time points away from the bang in both directions.
  - Zero net C-odd charge at the CPT-fixed surface is the textbook consequence of that symmetry.
  - Boyle and Turok (2021) develop the arrow-of-time explanation further.
  - Search used: "CPT-symmetric universe Boyle Finn Turok entropy arrow of time away from Bang both directions baryon asymmetry".
  - Sources: [arXiv:1803.08928 (PDF)](https://arxiv.org/pdf/1803.08928), [ADS: PRL 121, 251301](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract), [arXiv:2109.06204](https://www.arxiv.org/abs/2109.06204), [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe), [PIRSA talk](https://pirsa.org/18040100).
- **Verdict: not worth keeping.** It is a correct but empty corollary of a definition chosen to make it true.
