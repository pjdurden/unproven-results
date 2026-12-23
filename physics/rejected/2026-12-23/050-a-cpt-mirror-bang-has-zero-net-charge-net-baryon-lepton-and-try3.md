# A CPT-mirror Bang has zero net charge: net baryon, lepton and neutrino-helicity densities are odd in conformal time

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-charge-net-baryon-lepton-and-try3.lean](050-a-cpt-mirror-bang-has-zero-net-charge-net-baryon-lepton-and-try3.lean)

## Result

Define three net densities by summing over all species at conformal time τ:
- the net baryon density B(τ) = Σ_s B_s n_s(τ),
- the net lepton density L(τ) = Σ_s L_s n_s(τ),
- the net neutrino helicity density H_ν(τ) = Σ over neutrino species of h_s n_s(τ).

In a CPT-mirror universe:
1. B, L and H_ν are odd functions of conformal time. The pre-Bang branch carries exactly the opposite matter-antimatter asymmetry, lepton asymmetry and neutrino handedness that our branch has at the mirrored time.
2. At the Bang itself, B(0) = L(0) = H_ν(0) = 0. The universe starts with no net baryon number, no net lepton number and no net neutrino handedness, whatever the particle content. So any asymmetry we see today must have been produced dynamically after τ = 0. It cannot be an initial condition.
3. The comoving baryon asymmetry a(τ)³ B(τ) is even in τ. The physical asymmetry changes sign across the Bang, and so does the scale factor. The two sign flips cancel, so both branches carry the same comoving asymmetry.

## How it follows from the hypothesis

1. **Reindexing lemma (`odd_sum`).** Let f be a species weight that is odd under conjugation, f(conj s) = −f(s). The density clause of the Hypothesis gives n_s(−τ) = n_{conj s}(τ). So Σ_s f(s) n_s(−τ) = −Σ_s f(conj s) n_{conj s}(τ). Since conj is an involution it is a permutation of the species, and the sum over conj s equals the sum over s. Therefore Σ_s f(s) n_s(−τ) = −Σ_s f(s) n_s(τ).
2. **Applying the lemma.** The CPT facts in World make three weights odd: baryon number (`baryon_conj`), lepton number (`lepton_conj`), and helicity restricted to neutrinos (`helicity_conj` together with `neutrino_conj`, which says conj keeps neutrinos as neutrinos). So B, L and H_ν are odd.
3. **Neutrality at the Bang.** An odd function at τ = 0 satisfies X(0) = −X(0), so X(0) = 0.
4. **Comoving asymmetry.** The scale-factor clause gives a(−τ) = −a(τ). Then a(−τ)³ B(−τ) = (−a(τ))³ (−B(τ)) = a(τ)³ B(τ).

## Why the hypothesis is needed

Without the CPT mirror, nothing stops the universe from starting with a net baryon number. The counterexample world has two species, a baryon (B = +1) and its antibaryon (B = −1), swapped by conj. It contains one unit of baryons and no antibaryons at all times. Every World axiom holds, including the CPT-theorem facts about single particles. But B(0) = 1 ≠ 0, so Result fails.

The proof uses the C part of the Hypothesis (the density map through `conj`) and the T/P part (the odd scale factor). It does not use the entropy clause.

```lean
/-- net baryon number density at conformal time τ -/
def netBaryon (w : World) (τ : ℝ) : ℝ :=
  ∑ s, (w.baryon s : ℝ) * w.density s τ

/-- net lepton number density at conformal time τ -/
def netLepton (w : World) (τ : ℝ) : ℝ :=
  ∑ s, (w.lepton s : ℝ) * w.density s τ

/-- net neutrino helicity density at conformal time τ -/
def netNuHelicity (w : World) (τ : ℝ) : ℝ :=
  ∑ s, (if w.isNeutrino s then (w.helicity s : ℝ) else 0) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ) ∧
  (∀ τ : ℝ, netLepton w (-τ) = - netLepton w τ) ∧
  (∀ τ : ℝ, netNuHelicity w (-τ) = - netNuHelicity w τ) ∧
  (netBaryon w 0 = 0 ∧ netLepton w 0 = 0 ∧ netNuHelicity w 0 = 0) ∧
  (∀ τ : ℝ, w.a (-τ) ^ 3 * netBaryon w (-τ) = w.a τ ^ 3 * netBaryon w τ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The five clauses of Result line up with English items 1–3 and the formal parts are fine. The English then claims more than Result says:
- "So any asymmetry we see today must have been produced dynamically after τ = 0. It cannot be an initial condition." Result has no dynamics and no time evolution, so this is a physical reading that Lean never checks.
- "Whatever the particle content" is acceptable, since Result holds for every World. The dynamical-origin claim still makes the summary claim more than the theorem.

**FROM_WILD.** Result is the density clause of the Hypothesis summed against odd weights, and nothing more.
- The density clause says n_s(−τ) = n_{conj s}(τ). Because conj is an involution, it permutes the species, so Σ f(s) n_s(−τ) = −Σ f(s) n_s(τ) for any weight that is odd under conj. That is a one-line reindexing.
- B(0) = 0 follows from evaluating an odd function at 0. In fact the Hypothesis already gives n_s(0) = n_{conj s}(0) for every species: particle and antiparticle densities are equal at the Bang. Neutrality of every charge is just that fact restated, so the Hypothesis assumes a neutral Bang outright rather than deriving it.
- The comoving clause is the algebra (−1)³(−1) = 1 applied to a(−τ) = −a(τ).
- None of the physics in BFT is used: no vacuum selection, no analytic continuation through the Bang, no conformal-symmetry argument, and no link to the 4.8×10⁸ GeV right-handed neutrino. The entropy clause isn't used either.
- The counterexample in "why the hypothesis is needed" is trivial. It shows only that you can't get the symmetry without assuming it.

So Result is a restatement, or direct corollary, of the Hypothesis as formalised.

**NOVELTY.** That the pre-Bang branch is the CPT image, carrying opposite baryon and lepton number and opposite helicity, is what "universe–antiuniverse pair" means in BFT. They describe the CPT-symmetric state as giving a new interpretation of the baryon asymmetry. The neutrality of the state at τ = 0 is implicit in their construction. One search found no separate formal statement of "odd net charges", but the content is definitional and not new.

Sources:
- [arXiv:1803.08928 (CPT-Symmetric Universe)](https://alphaxiv.org/abs/1803.08928)
- [PRL 121, 251301 (ADS abstract)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:1803.08930 (The Big Bang, CPT, and neutrino dark matter)](https://arxiv.org/abs/1803.08930v2)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [arXiv:2002.07550 (CPT Symmetry in Projective de Sitter Universes)](https://arxiv.org/pdf/2002.07550)

Verdict: not worth keeping. The result is a decorative relabelling of the assumption.
