# In a CPT-mirror universe every C-odd net charge is an odd function of conformal time, and the mirror's baryon-to-entropy ratio is the exact negative of ours

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-universe-every-c-odd-net-charge-is-an-odd-fu-try3.lean](050-in-a-cpt-mirror-universe-every-c-odd-net-charge-is-an-odd-fu-try3.lean)

## Result
Write n_s(τ) for the number density of species s at conformal time τ. For any weight q on species, the net density is Q_q(τ) = Σ_s q(s) n_s(τ). If the hypothesis holds:

1. **C-odd charges.** Call q C-odd when q(s̄) = -q(s). Examples are baryon number, lepton number and helicity. For every such q, Q_q(-τ) = -Q_q(τ) at all τ.
2. **C-even weights.** Call q C-even when q(s̄) = q(s). Examples are mass and a neutrino count. For every such q, Q_q(-τ) = Q_q(τ). In particular the mass density ρ is even in τ.
3. **Baryon-to-entropy ratio.** η_B = n_B / S satisfies η_B(-τ) = -η_B(τ) at every τ, and the lepton ratio η_L does the same. So whatever baryon asymmetry we measure at time τ, the pre-Bang universe has exactly the opposite one at time -τ.
4. **At the Bang.** The net baryon density, net lepton density and net helicity density are all exactly zero.

None of this assumes that any density or the entropy is continuous or differentiable. When S(τ) = 0, clause 3 holds with Lean's convention that x/0 = 0.

## How it follows from the hypothesis
1. **Relabelling by antiparticles.** `conj` is an involution, so it is a permutation of the species. Any sum over species is therefore unchanged when each s is replaced by s̄ (`conj_sum`).
2. **Reflection formula (`reflect`).** The density clause of the hypothesis gives n_s(-τ) = n_{s̄}(τ). Relabelling by step 1 then gives Q_q(-τ) = Σ_s q(s̄) n_s(τ). This is the only place the hypothesis's antimatter (C) clause is used, and every later clause depends on it.
3. **Odd and even charges.** For a C-odd q, substitute q(s̄) = -q(s) and pull the sign out of the sum. This gives Q_q(-τ) = -Q_q(τ) (`odd_charge`). For a C-even q the same substitution gives Q_q(-τ) = Q_q(τ) (`even_charge`).
4. **Specific quantities.** The World fields `baryon_conj`, `lepton_conj` and `helicity_conj` show that baryon number, lepton number and helicity, cast to ℝ, are C-odd. `mass_conj` shows that mass is C-even.
5. **Ratios.** The hypothesis's entropy clause gives S(-τ) = S(τ). Together with step 3 this gives n_B(-τ)/S(-τ) = -n_B(τ)/S(τ), and the same for lepton number.
6. **At the Bang.** Put τ = 0 in step 3. Since -0 = 0, this gives Q(0) = -Q(0), so Q(0) = 0.

## Why the hypothesis is needed
The World axioms leave the τ < 0 densities completely free. Take the one-species World `wExp` with n(τ) = e^τ. All World axioms hold. The C-even weight q = 1 gives Q(-1) = e^{-1} but Q(1) = e, so clause 2 fails and the Result is false. Without the mirror relation between the two branches there is no link between the pre-Bang and post-Bang charge content.

```lean
/-- net density of a species-weighted quantity `q` at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def baryonDensity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.baryon s : ℝ)) τ
def leptonDensity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.lepton s : ℝ)) τ
def helicityDensity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.helicity s : ℝ)) τ
def massDensity (w : World) (τ : ℝ) : ℝ := netCharge w w.mass τ

def Result (w : World) : Prop :=
  (∀ q : Fin w.n → ℝ, (∀ s, q (w.conj s) = - q s) →
      ∀ τ, netCharge w q (-τ) = - netCharge w q τ) ∧
  (∀ q : Fin w.n → ℝ, (∀ s, q (w.conj s) = q s) →
      ∀ τ, netCharge w q (-τ) = netCharge w q τ) ∧
  (∀ τ, baryonDensity w (-τ) / w.entropy (-τ) = - (baryonDensity w τ / w.entropy τ)) ∧
  (∀ τ, leptonDensity w (-τ) / w.entropy (-τ) = - (leptonDensity w τ / w.entropy τ)) ∧
  (∀ τ, massDensity w (-τ) = massDensity w τ) ∧
  baryonDensity w 0 = 0 ∧ leptonDensity w 0 = 0 ∧ helicityDensity w 0 = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The four English clauses line up with Result's conjuncts:
- the general C-odd statement
- the general C-even statement
- the baryon and lepton ratio identities, with the x/0 convention stated
- mass density even in τ
- the baryon, lepton and helicity densities vanish at τ=0

The English gives "neutrino count" and helicity as examples. Both are covered by the general clauses through `neutrino_conj` and `helicity_conj`, so nothing extra is claimed.

**FROM_WILD.** The answer is NO because the Result just restates the hypothesis.
- The density clause n_s(−τ) = n_{s̄}(τ) already is the statement "the pre-Bang branch is the C-conjugate of ours." Summing it against a weight q and reindexing by the involution `conj` is finite-sum bookkeeping.
- The entropy clause is assumed outright (S even), so the η_B ratio result just carries over what was put in.
- The τ=0 result is the trivial step Q(0) = −Q(0) ⇒ Q(0) = 0, a direct consequence of the hypothesis.
- The scale-factor clause, which carries the actual cosmology (a odd through the Bang), is never used.
- The physically wild content plays no role in the proof: the CPT-selected vacuum, analytic continuation through the Bang, and the 4.8×10⁸ GeV right-handed neutrino dark matter.
- Calling the vanishing net helicity, baryon and lepton number "at the Bang" a result is also physically empty. In the model a(0)=0 and the densities there are singular, and the formalization only gets a finite zero because it ignores continuity and divergence.

In short, any World satisfying "pre-Bang = C-image" gives odd C-odd charges and even C-even charges. That is a special case of what the definition says, not a consequence of the Boyle–Finn–Turok physics.

**NOVELTY.** The universe/anti-universe pair, with the pre-Bang side having the opposite matter content and reversed time, is the headline claim of Boyle, Finn and Turok (PRL 121, 251301). Their papers also discuss the opposite baryon asymmetry in this picture. A web search confirmed all of this; nothing new here.

Not worth keeping.

Sources:
- [arXiv:1803.08928 (alphaxiv)](https://alphaxiv.org/abs/1803.08928)
- [ADS: CPT-Symmetric Universe, PRL](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:1803.08930 (companion paper)](https://arxiv.org/abs/1803.08930v2)
- [PIRSA talk](https://pirsa.org/18040100)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
