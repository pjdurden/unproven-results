# Under the CPT-mirror hypothesis, the Bang has the lowest entropy and zero net baryon and lepton number

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [050-under-the-cpt-mirror-hypothesis-the-bang-has-the-lowest-entr-try1.lean](050-under-the-cpt-mirror-hypothesis-the-bang-has-the-lowest-entr-try1.lean)

## Result
In any World where the pre-Bang branch is the CPT image of our branch:
1. The entropy at the Bang (τ = 0) is the minimum over all conformal time: S(0) ≤ S(τ) for every τ, including τ < 0.
2. Before the Bang, entropy never increases as τ increases. Seen from our side, time's arrow points backward there.
3. At the Bang the net baryon number density Σ_s B_s n_s(0) is exactly zero, and so is the net lepton number density Σ_s L_s n_s(0).

Nothing in the World assumptions forces any of these. The second law is only imposed for τ ≥ 0, and the abundances of different species are otherwise unconstrained.

## How it follows from the hypothesis
1. `sum_conj`: `conj` is an involution, so it is a permutation of the species. Reindexing any sum over species by `conj` leaves the sum unchanged.
2. `netCharge_odd`: let q be a charge that flips sign under conj (baryon or lepton number). The density clause of the hypothesis gives n_s(−τ) = n_{conj s}(τ). Reindexing with step 1 turns Σ q_s n_s(−τ) into Σ q_{conj s} n_s(τ), which equals −Σ q_s n_s(τ). So the net charge density is an odd function of conformal time.
3. `netCharge_zero`: an odd function vanishes at 0. Setting τ = 0 gives Q(0) = −Q(0), so Q(0) = 0. This is applied to baryon number and to lepton number.
4. The entropy clause gives S(τ) = S(−τ). For τ ≥ 0, the second law on our side gives S(0) ≤ S(τ). For τ < 0, S(τ) = S(−τ) ≥ S(0), again by the second law.
5. For τ₁ ≤ τ₂ ≤ 0, mirror both times: 0 ≤ −τ₂ ≤ −τ₁. The second law gives S(−τ₂) ≤ S(−τ₁), so S(τ₂) ≤ S(τ₁). Entropy therefore decreases as τ increases toward the Bang.

## Why the hypothesis is needed
Take a one-species World with entropy S(τ) = τ. It obeys the second law for τ ≥ 0, but S(−1) = −1 < 0 = S(0), so the Bang is not the entropy minimum. Separately, a World with a particle and its antiparticle can have only the particle present at τ = 0, which gives nonzero net baryon number there. The World axioms say nothing about τ < 0 and do not link different species, so only the mirror relation produces these results. The converse does not hold: the Result says nothing about the scale factor.

```lean
/-- Net density of a conserved charge `q` (e.g. baryon or lepton number) at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  (∀ τ₁ τ₂ : ℝ, τ₁ ≤ τ₂ → τ₂ ≤ 0 → w.entropy τ₂ ≤ w.entropy τ₁) ∧
  netCharge w w.baryon 0 = 0 ∧
  netCharge w w.lepton 0 = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three claims in the English version match the conjuncts of `Result` one for one: S(0) ≤ S(τ) for all τ; entropy is non-increasing for τ₁ ≤ τ₂ ≤ 0; and net baryon and lepton densities are zero at τ = 0. The other English text explains the proof or why the hypothesis is needed, and adds no claims. Note one overreach in the wording. "Seen from our side, time's arrow points backward there" is an interpretation of the inequality, not something `Result` states.
- **FROM_WILD.** This fails on restatement and triviality grounds.
  - The hypothesis is not the physics of Boyle, Finn and Turok (CPT selecting the vacuum state of quantum fields on a two-sheeted spacetime). It is three symmetry clauses written in by hand.
  - Result (1)–(2) follow almost directly from those clauses. Clause 3 makes entropy even (S(−τ) = S(τ)), and the World only imposes the second law for τ ≥ 0. Combining them gives a minimum at 0 and decreasing entropy before the Bang, with no other ingredient. The "arrow of time reversal" is therefore an assumption restated, not derived.
  - Result (3) is the fact that an odd function vanishes at 0. Clause 2 combined with charges that flip sign under conj makes net charge odd in τ. It is a special case of the density clause evaluated at τ = 0.
  - None of the content the summary calls wild is used: dark matter as a 4.8e8 GeV right-handed neutrino, the vacuum selection, the neutrino-sector predictions. The scale-factor clause and the isDarkMatter and helicity fields play no part.
  - Physically, finite number densities at a(0) = 0 are a modelling artefact; the real densities are singular at the Bang. Zero net charge on the CPT-symmetric slice is also built into any C-symmetric state by construction.
- **NOVELTY.** In the source picture it is standard that the pre-Bang branch is the CPT image (an antimatter universe running backward) and that the thermodynamic arrow points away from the Bang on both sides. That is the main pitch of arXiv:1803.08928, developed in Boyle & Turok 2021 (arXiv:2109.06204), "why the thermodynamic arrow of time points away from the bang." My search found no paper that states "net B = L = 0 at τ = 0" in those words. But it follows immediately from CPT-invariance of the state, so it is not a new result.
- **Verdict:** not worth keeping. It restates the encoded symmetry assumptions, and the wild part of the hypothesis does no work.

Searches/URLs:
- [CPT-Symmetric Universe (arXiv:1803.08928 record)](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.1803.08928)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://www.arxiv.org/abs/2109.06204)
- [ar5iv HTML of 2109.06204](https://ar5iv.labs.arxiv.org/html/2109.06204)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [PIRSA talk 18040100](https://pirsa.org/18040100)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
