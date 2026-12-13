# CPT mirror at the Bang: the Bang is the global entropy minimum and carries zero net baryon number, lepton number and helicity

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [050-cpt-mirror-at-the-bang-the-bang-is-the-global-entropy-minimu-try3.lean](050-cpt-mirror-at-the-bang-the-bang-is-the-global-entropy-minimu-try3.lean)

## Result
Take any World where the CPT-mirror hypothesis holds. Write B(τ), L(τ) and H(τ) for the net baryon-number, lepton-number and helicity densities. Each is the sum over species of charge × number density. Then:

1. **The Bang is a global entropy minimum.** S(0) ≤ S(τ) for every conformal time τ, on both sides of the Bang.
2. **Time's arrow reverses before the Bang.** On the pre-Bang branch, entropy decreases as τ moves toward the Bang: if σ ≤ τ ≤ 0 then S(τ) ≤ S(σ).
3. **The pre-Bang universe carries the opposite charges.** B(−τ) = −B(τ), L(−τ) = −L(τ) and H(−τ) = −H(τ) for every τ.
4. **The Bang has no net charge.** B(0) = L(0) = H(0) = 0. So any baryon or lepton asymmetry seen today must have been produced dynamically after the Bang. It cannot be an initial condition.

## How it follows from the hypothesis
1. **Reindexing.** C-conjugation on species is an involution, so it is a bijection of the finite species set. The sum over species can therefore be reindexed by s ↦ conj s.
2. **Any C-odd charge has an odd net density.** Let q be a charge with q(conj s) = −q(s). The density clause gives density s (−τ) = density (conj s) τ. Reindexing then gives Σ q(s)·n_s(−τ) = Σ q(s)·n_{conj s}(τ) = −Σ q(s)·n_s(τ).
3. **The charges are C-odd.** The CPT-theorem fields of World make baryon number, lepton number and helicity all C-odd. Step 2 then gives part 3 of the Result.
4. **Zero at the Bang.** At τ = 0, step 2 reads Q(0) = −Q(0), so Q(0) = 0. This gives part 4.
5. **Entropy minimum.** The entropy clause makes S even. For τ ≥ 0, the second law gives S(0) ≤ S(τ). For τ < 0, S(τ) = S(−τ) ≥ S(0). This gives part 1.
6. **Reversed arrow.** If σ ≤ τ ≤ 0, then 0 ≤ −τ ≤ −σ. Monotonicity on [0, ∞) and evenness give S(τ) = S(−τ) ≤ S(−σ) = S(σ). This gives part 2.

## Why the hypothesis is needed
The World axioms only impose the second law for τ ≥ 0, and nothing in them links the two branches. Take the trivial World and set S(τ) = min(τ, 0). This S is monotone, so it satisfies the second law. But S(−1) = −1 < 0 = S(0), so the Bang is not an entropy minimum and the Result fails.

The density clause (the antimatter mirror) is what forces the net charges to vanish. The entropy clause is what makes the Bang the entropy minimum. The scale-factor clause is not used anywhere.

```lean
/-- net density of a species-level charge `q` at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def netBaryon (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => ((w.baryon s : ℚ) : ℝ)) τ
def netLepton (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => ((w.lepton s : ℚ) : ℝ)) τ
def netHelicity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => ((w.helicity s : ℤ) : ℝ)) τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  (∀ σ τ : ℝ, σ ≤ τ → τ ≤ 0 → w.entropy τ ≤ w.entropy σ) ∧
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ) ∧
  (∀ τ : ℝ, netLepton w (-τ) = - netLepton w τ) ∧
  (∀ τ : ℝ, netHelicity w (-τ) = - netHelicity w τ) ∧
  netBaryon w 0 = 0 ∧ netLepton w 0 = 0 ∧ netHelicity w 0 = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Why MATCH is NO.** Parts 1–4 of the English claim do line up with `Result`. But the English goes on to say "any baryon or lepton asymmetry seen today must have been produced dynamically after the Bang. It cannot be an initial condition." `Result` says nothing like this. The World has no dynamics, no equations of motion and no notion of producing a charge, so this is the author's reading, not a theorem. Also, the helicity part only shows that the label `helicity` is odd under `conj`. That is a modelling field, not the actual CPT behaviour of particle spin.
- **Why FROM_WILD is NO.** The result is basically the hypothesis said again.
  - The charge parts (3 and 4) come from the density clause by reindexing the sum through the involution `conj`. The zero at the Bang is just Q(0) = −Q(0). The clause "species abundance before the Bang equals its antiparticle's abundance after" is close to the definition of "net C-odd charge is odd in τ".
  - The entropy parts (1 and 2) come straight from the entropy-evenness clause plus the second-law assumption on τ ≥ 0. Evenness was written into the hypothesis by hand. A function that is even and rises on [0,∞) has its minimum at 0 and falls on (−∞,0] by elementary reasoning.
  - The author admits the scale-factor clause is never used. So nothing uses the physical content of Boyle–Finn–Turok: choosing the CPT-invariant vacuum on the analytically continued FLRW spacetime, the Bogoliubov/thermal derivation, or the 4.8e8 GeV right-handed neutrino. Only the mirror bookkeeping that was put in by hand is used.
- **Why NOVELTY is KNOWN.** The BFT paper itself already frames the pre-Bang branch as the CPT image (an antimatter universe) and has the thermodynamic arrow pointing away from the Bang in both directions. The same "entropy minimum at the Bang, two-headed arrow of time" picture is older still (Carroll–Chen 2004; Barbour–Koslowski–Mercati 2014). Zero net CPT-odd charge in a CPT-invariant state is standard. One standard web search found the BFT paper and a 2020 follow-up comparing it with another model; I didn't search further, because nothing here goes beyond what the paper says.
- **Verdict:** not worth keeping. It is a definitional restatement with extra interpretation in the English write-up.

Sources:
- [arXiv:1803.08928 (alphaxiv)](https://alphaxiv.org/abs/1803.08928)
- [PRL 121, 251301 abstract (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [arXiv:2002.07550, follow-up comparison](https://arxiv.org/pdf/2002.07550)
