# In a CPT-mirror universe, net baryon, lepton and neutrino-helicity densities are odd in conformal time and vanish at the Bang

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-universe-net-baryon-lepton-and-neutrino-heli-try3.lean](050-in-a-cpt-mirror-universe-net-baryon-lepton-and-neutrino-heli-try3.lean)

## Result

Take any World that satisfies the CPT-mirror hypothesis. Define four densities at conformal time τ:

- B(τ), the net baryon density: the sum over species of baryon number times number density.
- L(τ), the net lepton density, defined the same way.
- N(τ), the net neutrino helicity density: the sum over neutrino species of helicity times number density.
- ρ(τ), the rest-mass density: the sum over species of mass times number density.

Then:

1. B, L and N are odd in conformal time: B(-τ) = -B(τ), L(-τ) = -L(τ), N(-τ) = -N(τ) for every τ. Any baryon or lepton excess we see at time τ after the Bang is matched by an equal and opposite excess at -τ. So the pre-Bang branch really is an antimatter universe. It also has the opposite net neutrino handedness.
2. The rest-mass density is even: ρ(-τ) = ρ(τ). Both branches gravitate the same way.
3. At the Bang the universe is exactly neutral and unpolarized: B(0) = L(0) = N(0) = 0. Weighted by helicity, left-handed and right-handed neutrino abundances cancel exactly at τ = 0.

## How it follows from the hypothesis

1. **General sum rule (`charge_odd`).** Let q be any weight on species that flips sign under conjugation: q(conj s) = -q(s). By the antimatter clause of the hypothesis, the sum of q(s)·n_s(-τ) equals the sum of q(s)·n_{conj s}(τ). `conj` is an involution, so it is a bijection of the species. Re-index the sum by t = conj s. The sum becomes the sum of q(conj t)·n_t(τ), which is the sum of -q(t)·n_t(τ), which is -Q(τ).
2. **Baryon and lepton number.** The CPT fields `baryon_conj` and `lepton_conj`, cast to ℝ, show that these weights flip sign. Step 1 then makes B and L odd.
3. **Neutrino helicity.** The weight is "helicity if the species is a neutrino, else 0". It flips sign because conjugation keeps neutrinos neutrinos (`neutrino_conj`) and reverses helicity (`helicity_conj`). Step 1 then makes N odd.
4. **Mass density (`mass_even`).** The same re-indexing with `mass_conj` (mass is unchanged by conjugation) gives ρ(-τ) = ρ(τ).
5. **Neutral Bang (`odd_zero`).** An odd function satisfies f(0) = f(-0) = -f(0), so f(0) = 0. Apply this to B, L and N.

## Why the hypothesis is needed

The World structure puts no constraint at all on densities before the Bang. Take the world `wTilt`: one massive species of mass 1, with density 1 after the Bang and 0 before it. Then ρ(1) = 1 but ρ(-1) = 0, so the mass-density clause of Result fails. More generally, every clause relies on the antimatter part of the hypothesis (density s (-τ) = density (conj s) τ) together with the re-indexing over the conjugation bijection. The scale-factor and entropy clauses of the hypothesis play no role.

```lean
/-- net density of a species-weighted charge q at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

/-- net baryon number density -/
def baryonDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => (w.baryon s : ℝ)) τ

/-- net lepton number density -/
def leptonDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => (w.lepton s : ℝ)) τ

/-- net neutrino helicity density -/
def neutrinoHelicityDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => if w.isNeutrino s = true then (w.helicity s : ℝ) else 0) τ

/-- rest-mass density -/
def massDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w w.mass τ

/-- Baryon, lepton and neutrino-helicity densities are odd in conformal time (the pre-Bang
branch carries the opposite asymmetries), the rest-mass density is even, and at the Bang the
universe is exactly baryon-, lepton- and neutrino-helicity-neutral. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, baryonDensity w (-τ) = - baryonDensity w τ) ∧
  (∀ τ : ℝ, leptonDensity w (-τ) = - leptonDensity w τ) ∧
  (∀ τ : ℝ, neutrinoHelicityDensity w (-τ) = - neutrinoHelicityDensity w τ) ∧
  (∀ τ : ℝ, massDensity w (-τ) = massDensity w τ) ∧
  baryonDensity w 0 = 0 ∧ leptonDensity w 0 = 0 ∧ neutrinoHelicityDensity w 0 = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English lists exactly what Result states: B, L and N are odd in conformal time, ρ is even, and B(0) = L(0) = N(0) = 0. Some of the wording reads more physics into it than the Lean contains. "Both branches gravitate the same way" is only the statement that rest-mass density is even. "Really is an antimatter universe" is an interpretation added on top. Neither line adds a new formal claim, so I counted this as a match.
- **The result restates the hypothesis.** The hypothesis's second clause, density s(−τ) = density(conj s)(τ), defines the mirror branch as the C-image of our branch. Result follows from that clause in three steps:
  - Re-index a finite sum over the involution `conj`.
  - Apply the World's own modelling fields (`baryon_conj`, `lepton_conj`, `helicity_conj`, `neutrino_conj`, `mass_conj`). These are the standard CPT facts about single particles, not part of the wild claim.
  - Use the fact that any odd function vanishes at 0.
  
  So Result just says, for each weighted charge, that the antiparticle-swap rule was assumed. Every clause comes from that one rule.
- **The wild content is never used.** The proof does not touch:
  - the odd scale factor (the actual "mirror through the Bang" geometry);
  - the entropy clause;
  - BFT's selection of a unique vacuum state;
  - the Z₂-stabilised right-handed neutrino of mass 4.8×10⁸ GeV;
  - the Majorana prediction for light neutrinos.
  
  Any rule of the form "a mirror branch with conjugated abundances" would give the same Result, whatever the cosmology.
- **The "neutral Bang" clause is an artefact.** It comes only from requiring the density functions to be odd and defined at τ = 0. Physically, number densities diverge as a → 0. BFT also get their asymmetry through a different mechanism, not by evaluating densities at the singularity. So "exactly neutral and unpolarized at the Bang" carries no physical prediction.
- **Novelty.** The papers themselves say that the pre-Bang branch is the CPT image of ours, with opposite baryon and lepton asymmetries and opposite helicities. That is the premise of the BFT pair, not a new consequence of it. My search ("Boyle Finn Turok CPT-symmetric universe baryon asymmetry opposite before Big Bang") found:
  - [arXiv:1803.08928](https://alphaxiv.org/abs/1803.08928) and its [PRL abstract on ADS](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract), which describe a universe–antiuniverse pair.
  - [arXiv:1803.08930](https://arxiv.org/abs/1803.08930v2) ("The Big Bang, CPT, and neutrino dark matter"), which covers the neutrino dark matter and the matter–antimatter asymmetry in this picture.
  - The [PIRSA talk](https://pirsa.org/18040100) and the [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe).
- **Verdict: discard.** The proof is valid, but it unpacks a definition and adds no physics.
