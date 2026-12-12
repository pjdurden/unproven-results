# A CPT-mirror Bang has zero net baryon and lepton number and minimal entropy

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean](050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean)

## Result
Define the net charge density of the universe for a per-species charge q as N_q(τ) = Σ_s q(s) · n_s(τ). In any CPT-symmetric universe pair:

1. Net baryon number and net lepton number are odd in conformal time: N_B(−τ) = −N_B(τ) and N_L(−τ) = −N_L(τ). The pre-Bang universe carries exactly the opposite matter asymmetry at every mirrored moment.
2. At the Bang, net baryon number, net lepton number and net helicity are all exactly zero. Any baryon or lepton asymmetry seen today therefore cannot be primordial. It has to be generated dynamically after τ = 0.
3. The Bang is a global minimum of entropy, so S(0) ≤ S(τ) for every τ, including τ < 0.
4. Before the Bang, entropy decreases in conformal time (it is antitone on τ ≤ 0). The thermodynamic arrow of time reverses on the far side of the Bang.

## How it follows from the hypothesis
1. The map C, s ↦ conj s, is an involution, so it is a permutation of the finite set of species. Because sums over a finite set can be reindexed by a permutation, Σ_s f(conj s) = Σ_s f(s).
2. Take any charge with q(conj s) = −q(s) (baryon number, lepton number, helicity). The density part of the hypothesis gives n_s(−τ) = n_{conj s}(τ). That turns N_q(−τ) into Σ_s q(s) n_{conj s}(τ). Since conj is an involution, write q(s) as q(conj(conj s)) and reindex by step 1. This gives Σ_s q(conj s) n_s(τ) = −N_q(τ).
3. Set τ = 0 in step 2. Then N_q(0) = −N_q(0), so N_q(0) = 0.
4. Entropy minimum: for τ ≥ 0 this is the second law. For τ < 0, mirror symmetry gives S(τ) = S(−τ), and −τ > 0 puts us back in the τ ≥ 0 case.
5. Reversed arrow: for x ≤ y ≤ 0, S(y) = S(−y) ≤ S(−x) = S(x). The middle step is the second law applied to 0 ≤ −y ≤ −x.

## Why the hypothesis is needed
The World only imposes the second law for τ ≥ 0 and says nothing about τ < 0. The world `wArrow` has entropy S(τ) = τ. It satisfies every World axiom, but its entropy keeps dropping into the past through the Bang, so S(−1) < S(0) and the Bang is not an entropy minimum. Result fails there. More generally, without the C-reflection of densities nothing forces net baryon or lepton number at τ = 0 to vanish.

```lean
/-- Net density of a per-species charge `q` at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netCharge w (fun s => (w.baryon s : ℝ)) (-τ)
      = - netCharge w (fun s => (w.baryon s : ℝ)) τ) ∧
  (∀ τ : ℝ, netCharge w (fun s => (w.lepton s : ℝ)) (-τ)
      = - netCharge w (fun s => (w.lepton s : ℝ)) τ) ∧
  netCharge w (fun s => (w.baryon s : ℝ)) 0 = 0 ∧
  netCharge w (fun s => (w.lepton s : ℝ)) 0 = 0 ∧
  netCharge w (fun s => (w.helicity s : ℝ)) 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English claims more than the Lean `Result` proves.
  - "Any baryon or lepton asymmetry seen today cannot be primordial; it has to be generated dynamically after τ = 0." `Result` says nothing about dynamics, generation mechanisms or what is observed today. It only says certain sums vanish at τ = 0.
  - "The thermodynamic arrow of time reverses" adds a physical reading to `AntitoneOn entropy (Iic 0)`.
  - "Why the hypothesis is needed" relies on a world called `wArrow` that is never defined in the Lean.
  - "Net helicity zero at the Bang" is in `Result`, but the English heading ("zero net baryon and lepton number and minimal entropy") leaves it out. The Lean and English do not line up item for item.
- **FROM_WILD fails.** The result is basically a restatement of how the hypothesis was encoded.
  - The `Hypothesis` sets two things by definition: n_s(−τ) = n_{conj s}(τ), and S(−τ) = S(τ).
  - Items 1–2: any charge with q(conj s) = −q(s) gives an odd sum, by reindexing over a finite involution. An odd function vanishes at 0. This is standard algebra on finite sums. The physics is in the input that "every species is mirrored by its antiparticle", which already means zero net charge at the mirror point.
  - Items 3–4: an even function that is monotone on [0, ∞) has its minimum at 0 and is antitone on (−∞, 0]. This is a one-line fact about real functions, and evenness was assumed directly.
  - The non-trivial part of the hypothesis, a(−τ) = −a(τ) (the analytic continuation through the Bang), is never used.
  - None of the wild physical content is touched: the vacuum selection, the 4.8e8 GeV right-handed neutrino dark matter, or the neutrino-sector predictions. What remains is "a symmetric setup has symmetric consequences".
- **Physics objection.** In Boyle–Finn–Turok, the CPT reflection relates a state to its own image. The matter asymmetry today is attributed to the choice of vacuum and to post-Bang dynamics. Zero net charges at the reflection surface are built into the setup, not derived from it.
- **NOVELTY: KNOWN.** CPT symmetry of the state across the Bang, and its implications for the arrow of time, are already discussed in the source paper and its follow-ups.
  - Search: "Boyle Turok CPT-symmetric universe entropy big bang mirror baryon asymmetry".
  - [arXiv:1803.08928](https://arxiv.org/pdf/1803.08928) (the CPT-symmetric universe/anti-universe pair)
  - [arXiv:1803.08930](https://arxiv.org/abs/1803.08930v2) (CPT selects the vacuum; discusses the origin of the asymmetry)
  - [arXiv:2109.06204](https://www.arxiv.org/abs/2109.06204) (two-sheeted spacetime; explains the thermodynamic arrow of time)
  - [arXiv:2603.22381](https://arxiv.org/html/2603.22381v2) (mirror universe with global CPT, asymmetry generated after the Bang)
  - [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- **Verdict:** not worth keeping.
