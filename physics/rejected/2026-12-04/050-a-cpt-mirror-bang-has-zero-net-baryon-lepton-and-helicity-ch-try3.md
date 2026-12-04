# A CPT-mirror Bang has zero net baryon, lepton and helicity charge and is the minimum of entropy

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-baryon-lepton-and-helicity-ch-try3.lean](050-a-cpt-mirror-bang-has-zero-net-baryon-lepton-and-helicity-ch-try3.lean)

## Result
Write B(τ) = Σ_s B_s n_s(τ) for the net baryon-number density, and similarly L(τ) for lepton number and H(τ) for helicity (each species weighted by its quantum number). Assume the CPT-mirror hypothesis. Then:

1. Net baryon density and net lepton density are odd in conformal time: B(−τ) = −B(τ) and L(−τ) = −L(τ). The pre-Bang universe has exactly the opposite asymmetry at the mirrored time.
2. At the Bang, net baryon density, net lepton density and net helicity density are all exactly zero. So no matter-antimatter asymmetry and no chiral asymmetry can be primordial. Any baryon or lepton asymmetry we see must have been generated dynamically after τ = 0.
3. The Bang is the global entropy minimum of the whole two-sheeted spacetime: S(0) ≤ S(τ) for every τ. Before the Bang, entropy is antitone in τ, so the thermodynamic arrow of time points backward there.

None of this holds in a general World. The second law is only assumed for τ ≥ 0, and densities before the Bang are unconstrained.

## How it follows from the hypothesis
1. **Sum relabelled by charge conjugation.** The hypothesis gives n_s(−τ) = n_{conj s}(τ). Because conj is an involution, it is a bijection of the species set. Using conj∘conj = id, each term q_s n_s(−τ) equals q_{conj(conj s)} n_{conj s}(τ). Reindexing the sum by the bijection conj (`Fintype.sum_bijective`) then gives Σ_s q_s n_s(−τ) = Σ_t q_{conj t} n_t(τ).
2. **CPT flips the charges.** The CPT fields of World say B, L and helicity change sign under conj. So the reindexed sum is Σ_t (−q_t) n_t(τ) = −Σ_t q_t n_t(τ). This shows that any C-odd net charge density is an odd function of τ (`netCharge_odd`). Baryon and lepton number are the instances in clause 1.
3. **An odd function vanishes at 0.** Setting τ = 0 gives f(0) = −f(0), so f(0) = 0 (`odd_zero`). This gives B(0) = L(0) = H(0) = 0.
4. **Entropy minimum.** For τ ≥ 0, S(0) ≤ S(τ) by the second law on our side. For τ < 0, mirror symmetry gives S(τ) = S(−τ) with −τ > 0, and the second law gives S(0) ≤ S(−τ) (`entropy_min`).
5. **Reversed arrow.** For x ≤ y ≤ 0 we have 0 ≤ −y ≤ −x. Then S(y) = S(−y) ≤ S(−x) = S(x), so S is antitone on (−∞, 0] (`entropy_antitone`).

## Why the hypothesis is needed
The World on its own does not link the two branches. The counterexample `wArrow` is a valid World with entropy S(τ) = τ, which obeys the second law for τ ≥ 0. It has S(−1) = −1 < 0 = S(0), so the Bang is not an entropy minimum and Result fails. Similarly, without the antimatter-mirror clause a World can have only baryons and no antibaryons at τ = 0, so B(0) ≠ 0. The charge clauses use specifically the C-part of the hypothesis (the pre-Bang branch is the antiparticle image), together with the CPT sign flips of the quantum numbers. The entropy clauses use the mirror symmetry of S together with the one-sided second law.

```lean
/-- Net density of a species-additive charge `q` at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

/-- Net baryon-number density. -/
def baryonDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => ((w.baryon s : ℚ) : ℝ)) τ

/-- Net lepton-number density. -/
def leptonDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => ((w.lepton s : ℚ) : ℝ)) τ

/-- Net helicity density. -/
def helicityDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => ((w.helicity s : ℤ) : ℝ)) τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, baryonDensity w (-τ) = - baryonDensity w τ) ∧
  (∀ τ : ℝ, leptonDensity w (-τ) = - leptonDensity w τ) ∧
  baryonDensity w 0 = 0 ∧
  leptonDensity w 0 = 0 ∧
  helicityDensity w 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Clauses 1–3 of the English match the seven conjuncts of `Result`. But the English also says that "no matter-antimatter asymmetry and no chiral asymmetry can be primordial" and that any observed asymmetry "must have been generated dynamically after τ = 0." `Result` contains no dynamics, no generation mechanism and no statement about observations. It only gives values of a few weighted sums at τ = 0. Calling S antitone on (−∞, 0] a "thermodynamic arrow of time pointing backward" is also interpretation, not content of the theorem. Clause 3 says "global entropy minimum of the whole two-sheeted spacetime," but `Result` only says S(0) ≤ S(τ) for a real function, with no spacetime structure behind it. Only helicity at τ = 0 is proved, not helicity being odd in τ, and the English is careful about that. The extra physical conclusions are still more than the theorem states, so a hostile reading gives NO.
- **FROM_WILD.** The `Hypothesis` is a definition of a symmetry, n_s(−τ) = n_{conj s}(τ) and S(−τ) = S(τ), and `Result` is that symmetry restated with a little algebra:
  - (a) Odd charge densities: reindex a finite sum by an involution and use the charge sign flips that are built into `World`.
  - (b) Zero at the Bang: an odd function vanishes at 0. At τ = 0 the hypothesis already says each species and its antiparticle have equal density, so zero net C-odd charge is immediate.
  - (c) Entropy: an even function that is monotone on [0, ∞) has its minimum at 0 and is antitone on (−∞, 0].
  
  The CPT flips of single-particle charges are modelling assumptions, not the wild part. The physically wild content of Boyle–Finn–Turok is never used: a unique CPT-invariant vacuum, analytic continuation through the Bang, the Z2-stabilised right-handed neutrino with mass 4.8×10⁸ GeV as dark matter, and the neutrino predictions. The hypothesis acts only as a symmetry ansatz, and the result is a direct consequence of it, close to a special case. That makes it a restatement, so NO.
- **NOVELTY.** That the pre-Bang branch is the antimatter, time-reversed CPT image, with the arrow of time pointing away from the Bang on both sides, is the paper's own framing ("universe/anti-universe pair"). The paper and its long companion also discuss the baryon asymmetry in this picture. The odd-function and even-entropy facts are textbook consequences of imposing a reflection symmetry. My search did not find these exact formal statements written out, but they are the hypothesis itself made explicit, not a new result.
- **Verdict:** not worth keeping. It formalises the symmetry and its trivial corollaries, and its physical gloss goes beyond what was proved.

Sources:
- [arXiv:1803.08928 CPT-Symmetric Universe](https://alphaxiv.org/abs/1803.08928)
- [PRL 121, 251301 abstract (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:1803.08930 The Big Bang, CPT, and neutrino dark matter](https://arxiv.org/abs/1803.08930v2)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [arXiv:2002.07550 (follow-up)](https://arxiv.org/pdf/2002.07550)
