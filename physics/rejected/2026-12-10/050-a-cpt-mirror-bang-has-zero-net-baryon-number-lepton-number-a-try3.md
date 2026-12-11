# A CPT-mirror Bang has zero net baryon number, lepton number and helicity, time-even mass density, and minimal entropy

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-baryon-number-lepton-number-a-try3.lean](050-a-cpt-mirror-bang-has-zero-net-baryon-number-lepton-number-a-try3.lean)

## Result
Define the net density of a per-species charge q at conformal time τ as Σ_s q(s)·n_s(τ), where n_s is the number density of species s. If the universe and its pre-Bang partner form a CPT-symmetric pair, then:

1. The net baryon density, net lepton density and net helicity density are odd functions of conformal time. For every τ, the value at −τ is minus the value at τ.
2. The rest-mass density Σ_s m_s n_s(τ) is an even function of conformal time.
3. At the Bang (τ = 0), the net baryon density, net lepton density and net helicity density are all exactly zero. The Bang carries no matter-antimatter asymmetry and no net handedness. Any baryon or lepton asymmetry seen today had to be produced after τ = 0, so it cannot be an initial condition.
4. The Bang is a global minimum of entropy. For every τ, on either side of the Bang, S(0) ≤ S(τ).

The hypothesis says nothing about baryon number, lepton number, helicity or mass. It only relates each species' density before the Bang to its antiparticle's density after it. The charge results come from combining that relation with the single-particle CPT facts in the World, and reindexing the sum over species through the particle-antiparticle map.

## How it follows from the hypothesis
1. **Reindexing lemma (`sum_conj`).** `conj` is an involution, so it is a bijection on the species. For any f, Σ_s f(conj s) = Σ_s f(s).
2. **Odd charges (`charge_odd`).** Take any charge with q(conj s) = −q(s). The density clause n_s(−τ) = n_{conj s}(τ) turns the net charge at −τ into Σ_s q(s) n_{conj s}(τ). Reindex with step 1 and use conj∘conj = id. This gives Σ_s q(conj s) n_s(τ), which equals −Σ_s q(s) n_s(τ).
3. **Even charges (`charge_even`).** The same argument with q(conj s) = q(s) shows the net density is even.
4. **Which charges qualify.** The World fields `baryon_conj`, `lepton_conj` and `helicity_conj` make baryon number, lepton number and helicity odd (after casting to ℝ). `mass_conj` makes mass even. Steps 2 and 3 then give parts 1 and 2 of the Result.
5. **Vanishing at the Bang (`odd_zero`).** Put τ = 0 in an odd function: x(0) = −x(0), so x(0) = 0.
6. **Entropy minimum (`entropy_min`).** For τ ≥ 0, use the second law on [0, ∞). For τ < 0, the entropy clause gives S(τ) = S(−τ) with −τ > 0, so the second law gives S(0) ≤ S(−τ).

## Why the hypothesis is needed
- `wArrow` is a valid World with entropy S(τ) = τ. It obeys the second law for τ ≥ 0, but S(−1) < S(0), so the Bang is not an entropy minimum. `Result` fails there (`needs`).
- `wAsym` is a valid World with two species, a baryon and an antibaryon, swapped by `conj`. Only the baryon is populated, at all times. Every CPT-theorem field holds, but the net baryon density at τ = 0 is 1, not 0 (`needs_charge`). So the charge-neutrality of the Bang does not come from the single-particle CPT facts alone. It needs the cosmological mirror relation between the two branches.

```lean
/-- Net density of a per-species charge `q` at conformal time `τ`. -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def netBaryon (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.baryon s : ℝ)) τ
def netLepton (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.lepton s : ℝ)) τ
def netHelicity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.helicity s : ℝ)) τ
def massDensity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => w.mass s) τ

/-- C-odd net densities are odd in conformal time and vanish at the Bang,
the rest-mass density is even, and the Bang is a global entropy minimum. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ) ∧
  (∀ τ : ℝ, netLepton w (-τ) = - netLepton w τ) ∧
  (∀ τ : ℝ, netHelicity w (-τ) = - netHelicity w τ) ∧
  (∀ τ : ℝ, massDensity w (-τ) = massDensity w τ) ∧
  netBaryon w 0 = 0 ∧ netLepton w 0 = 0 ∧ netHelicity w 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Items 1–4 of the English line up with `Result`. But item 3 also says "any baryon or lepton asymmetry seen today had to be produced after τ = 0, so it cannot be an initial condition." `Result` says nothing about today's universe, about how asymmetry is produced, or about initial conditions. It only says certain sums vanish at τ = 0. So the English says more than `Result` does. The phrase "net helicity" is also loose: it is a helicity-weighted sum of number densities, not a physical helicity density. I'm calling it NO on the overreach.
- **FROM_WILD:** The proof only uses the hypothesis's own definitions. The density clause is defined so that "pre-Bang density = antiparticle density post-Bang". The World puts in the C-odd charges and C-even mass by hand. Under those, odd net charges and even mass density follow from reindexing a finite sum over an involution. Vanishing at 0 is just "an odd function is 0 at 0". The entropy minimum is just "even function + monotone on [0,∞)". None of this uses the physics of the hypothesis. The only physical part, the odd scale factor (the reflection through the Bang), is never used in `Result`. The two countermodels (`wArrow`, `wAsym`) only show that the ansatz is not a consequence of the World, which is trivially true. Overall `Result` restates the symmetry ansatz in charge language.
- **NOVELTY:** That a CPT-invariant state carries no net C-odd charge at the CPT fixed point is standard. Boyle, Finn and Turok build their model on the post-bang universe being the CPT image of the pre-bang one, and they explicitly reinterpret the baryon asymmetry in that light. The search didn't turn up an explicit statement that entropy is minimal at the Bang. But a mirror-symmetric, monotone entropy having its minimum at the mirror point is the usual two-arrows-of-time picture and is immediate. Searched: "Boyle Finn Turok CPT-symmetric universe baryon asymmetry zero at bang entropy".
- **Verdict:** not worth keeping. It's a trivial corollary of the symmetry ansatz, the English overclaims, and the content is known.

Sources:
- [arXiv:1803.08928 (alphaXiv)](https://alphaxiv.org/abs/1803.08928)
- [ADS: CPT-Symmetric Universe, PRL 121, 251301](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
