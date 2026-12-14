# A CPT-mirror Bang starts with no baryon, lepton or helicity asymmetry and is the entropy minimum of all history

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-starts-with-no-baryon-lepton-or-helicity-a-try3.lean](050-a-cpt-mirror-bang-starts-with-no-baryon-lepton-or-helicity-a-try3.lean)

## Result
Suppose the universe is the CPT-symmetric pair proposed by Boyle, Finn and Turok. Then:

- **Charges flip sign through the Bang.** At every conformal time τ, the net baryon-number density and the net lepton-number density at −τ are exactly minus their values at +τ. The pre-Bang branch carries the opposite matter asymmetry at each mirrored moment.
- **No net charge or handedness at the Bang.** At τ = 0 the net baryon density, the net lepton density and the net helicity density are all exactly zero. So the asymmetry we observe cannot be an initial condition. It has to be generated after the Bang.
- **The Bang is the entropy minimum.** Total entropy is at least its Bang value at every time on either side. Before the Bang, entropy decreases as τ increases toward the Bang, so the arrow of time on that side points backward.

Here the net density of a charge q at time τ is Σ_s q(s)·n_s(τ).

## How it follows from the hypothesis
1. **Reindexing lemma.** Take any per-species charge q that changes sign under conjugation, q(conj s) = −q(s). The density clause n_s(−τ) = n_{conj s}(τ) turns each term q(s)·n_s(−τ) into −q(conj s)·n_{conj s}(τ).
2. Because conj is an involution, it is a permutation of the species. Summing over s is therefore the same as summing over conj s. This gives Σ q(s)·n_s(−τ) = −Σ q(s)·n_s(τ), so the net q-density is an odd function of conformal time.
3. CPT says single particles flip baryon number, lepton number and helicity under conj (`baryon_conj`, `lepton_conj`, `helicity_conj`). So step 2 applies to all three charges. That gives the first two parts of the Result.
4. At τ = 0, oddness reads x = −x, so x = 0. All three net densities vanish at the Bang.
5. For τ ≥ 0, the second law on our side gives S(0) ≤ S(τ). For τ < 0, the entropy clause gives S(τ) = S(−τ), and −τ > 0 gives S(0) ≤ S(−τ). So the Bang is the global entropy minimum.
6. Take x ≤ y ≤ 0. Mirror symmetry rewrites S(y) and S(x) as S(−y) and S(−x), with 0 ≤ −y ≤ −x. The second law then gives S(y) ≤ S(x). So entropy is antitone on τ ≤ 0: time's arrow is reversed before the Bang.

## Why the hypothesis is needed
The World structure says nothing about how the two branches relate.

- **Charges.** Nothing ties the densities at −τ to those at +τ, so a World can have any baryon excess at the Bang.
- **Entropy.** The second law only holds for τ ≥ 0. The `needs` theorem uses the World with S(τ) = τ. It obeys the second law on our side, but S(−1) = −1 < S(0), so the Bang is not an entropy minimum and the Result fails.

Each conclusion uses the C part of the hypothesis (the density mirror plus the CPT flip of charges) or the T part (entropy mirror). Combining the entropy mirror with the one-sided second law is what extends the arrow-of-time statement to the other side.

The scale-factor clause a(−τ) = −a(τ) is not used anywhere in the proof.

```lean
/-- Net density of a per-species charge `q` at conformal time τ: Σ_s q(s) n_s(τ). -/
def netDensity (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def netBaryon (w : World) (τ : ℝ) : ℝ := netDensity w (fun s => (w.baryon s : ℝ)) τ
def netLepton (w : World) (τ : ℝ) : ℝ := netDensity w (fun s => (w.lepton s : ℝ)) τ
def netHelicity (w : World) (τ : ℝ) : ℝ := netDensity w (fun s => (w.helicity s : ℝ)) τ

/-- Baryon and lepton asymmetries are reversed across the Bang, the Bang itself carries no
net baryon number, lepton number or helicity, and the Bang is the global entropy minimum,
with entropy decreasing toward it before the Bang (reversed arrow of time). -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ) ∧
  (∀ τ : ℝ, netLepton w (-τ) = - netLepton w τ) ∧
  netBaryon w 0 = 0 ∧
  netLepton w 0 = 0 ∧
  netHelicity w 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The bullet points mostly match the Lean Result: baryon and lepton densities are odd in τ; baryon, lepton and helicity densities are zero at τ=0; S(0) ≤ S(τ) for all τ; entropy is antitone on τ ≤ 0. But the English adds a physical claim that Result does not state: "So the asymmetry we observe cannot be an initial condition. It has to be generated after the Bang." Result says nothing about observation, about generation mechanisms, or about whether a zero-density state at a singular τ=0 (where a(0)=0, so number densities would diverge in a real FLRW model) means anything. The title's "entropy minimum of all history" is fine. The causal reading on top of it is more than Result says. Since unclear cases go to NO, this is NO.

**FROM_WILD.** Result is a restatement of Hypothesis, not a consequence of the wild physics:
- Charges: Hypothesis assumes n_s(−τ) = n_{conj s}(τ). Combined with the modelling field q(conj s) = −q(s) and the fact that an involution permutes a finite sum, the net charge is odd. An odd function is zero at 0. Both steps are elementary algebra.
- Entropy: Hypothesis assumes S(−τ) = S(τ). With the one-sided monotonicity built into World, "minimum at 0" and "antitone on τ ≤ 0" are the definition of an even function that increases on [0,∞), read on the other side. Nothing here uses CPT physics beyond the symmetry already written into Hypothesis.
- The wild content gets no work at all. The scale-factor clause is unused (the write-up says so). The predictions that actually matter, the 4.8e8 GeV right-handed-neutrino dark matter and the neutrino-sector predictions, are never used.
- The mirror-symmetric entropy is also a modelling choice for "time's arrow reverses", not something derived from CPT. CPT sends a state to its time reverse, and how entropy behaves under that is put in by hand. So the "reversed arrow" part is assumed, not shown.

**NOVELTY.** All of this is the content of the BFT proposal itself. The pre-Bang branch is the CPT image (antimatter, reversed time). The Bang state is CPT-symmetric, so the net C-odd charges there vanish. The 2021 Boyle–Turok follow-up explicitly argues that the thermodynamic arrow of time points away from the Bang in both directions. The Lean result is a formalised special case of statements already in these papers.
- Search: "Boyle Finn Turok CPT-symmetric universe baryon asymmetry opposite before bang entropy arrow of time"

**Verdict: not worth keeping.** The theorem is correct but trivial: it restates the symmetry assumption, and the English draws a physics conclusion the formal statement doesn't support.

Sources:
- [CPT-Symmetric Universe (Boyle, Finn, Turok, arXiv:1803.08928)](https://alphaxiv.org/abs/1803.08928)
- [PRL 121, 251301 (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [Boyle & Turok, arXiv:2109.06204 (arrow of time points away from the bang)](https://arxiv.org/pdf/2109.06204v1)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [CPT Symmetry in Projective de Sitter Universes, arXiv:2002.07550](https://arxiv.org/pdf/2002.07550)
