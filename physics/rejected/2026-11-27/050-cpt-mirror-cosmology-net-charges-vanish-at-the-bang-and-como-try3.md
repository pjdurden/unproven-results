# CPT-mirror cosmology: net charges vanish at the Bang, and comoving baryon and lepton charge is equal at mirrored times

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [050-cpt-mirror-cosmology-net-charges-vanish-at-the-bang-and-como-try3.lean](050-cpt-mirror-cosmology-net-charges-vanish-at-the-bang-and-como-try3.lean)

## Result
Take any World that satisfies the CPT-mirror hypothesis. The net density of a quantum number q at conformal time τ is N_q(τ) = Σ_s q(s)·n_s(τ), summed over all species. Here q is baryon number, lepton number or helicity. Then:

1. At the Bang, the net baryon-number, lepton-number and helicity densities are all exactly zero. This holds for any particle content and any abundances.
2. The comoving charge a(τ)³·N_B(τ) has the same value at τ and at −τ. So does a(τ)³·N_L(τ).
3. If our side has a baryon excess at some time τ > 0, then the pre-Bang branch has a net antibaryon excess at −τ.

Point 2 is the least obvious. Two things flip sign through the mirror. The local net density flips because the pre-Bang branch is antimatter. The factor a³ flips because the scale factor is odd. The two flips cancel, so the comoving charge has the same value on both sides of the Bang.

## How it follows from the hypothesis
1. **Charge oddness.** Let q be any species function that flips sign under conjugation, so q(conj s) = −q(s). The C-part of the hypothesis says n_s(−τ) = n_{conj s}(τ), so N_q(−τ) = Σ_s q(s)·n_{conj s}(τ). Because conj is an involution, it is a bijection of the species. Reindexing the sum by t = conj s gives Σ_t q(conj t)·n_t(τ) = −N_q(τ).
2. Baryon number, lepton number and helicity all flip sign under conj (CPT facts recorded in the World). So each N_q is an odd function of τ.
3. **Zero at the Bang.** Setting τ = 0 in step 1 gives N_q(0) = −N_q(0), so N_q(0) = 0.
4. **Comoving charge is mirror-even.** The T/P part of the hypothesis says a(−τ) = −a(τ). So a(−τ)³·N_q(−τ) = (−a(τ))³·(−N_q(τ)) = a(τ)³·N_q(τ).
5. **Antibaryon excess before the Bang.** If N_B(τ) > 0, then N_B(−τ) = −N_B(τ) < 0.

## Why the hypothesis is needed
The World puts no constraint on abundances, so nothing forces matter and antimatter to balance at τ = 0. The counterexample has two species: a baryon (B = +1) and its antibaryon (B = −1). The baryon has density 1 at all times and the antibaryon has density 0, so the net baryon density at the Bang is 1, not 0. Every single-particle CPT fact still holds in this world. What it lacks is the cosmological CPT relation between the two branches.

```lean
/-- net density of a species-level quantum number `q` at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def baryonQ (w : World) : Fin w.n → ℝ := fun s => (w.baryon s : ℝ)
def leptonQ (w : World) : Fin w.n → ℝ := fun s => (w.lepton s : ℝ)
def helicityQ (w : World) : Fin w.n → ℝ := fun s => (w.helicity s : ℝ)

def Result (w : World) : Prop :=
  (∀ τ : ℝ, (w.a (-τ)) ^ 3 * netCharge w (baryonQ w) (-τ)
      = (w.a τ) ^ 3 * netCharge w (baryonQ w) τ) ∧
  (∀ τ : ℝ, (w.a (-τ)) ^ 3 * netCharge w (leptonQ w) (-τ)
      = (w.a τ) ^ 3 * netCharge w (leptonQ w) τ) ∧
  netCharge w (baryonQ w) 0 = 0 ∧
  netCharge w (leptonQ w) 0 = 0 ∧
  netCharge w (helicityQ w) 0 = 0 ∧
  (∀ τ : ℝ, 0 < τ → 0 < netCharge w (baryonQ w) τ →
      netCharge w (baryonQ w) (-τ) < 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The three English points line up one-for-one with the six conjuncts of `Result`. Two conjuncts say comoving B and L charge are the same at τ and −τ. Three say net B, L and helicity are zero at τ=0. One says a baryon excess at τ>0 means an antibaryon excess at −τ. The English doesn't claim anything extra. "Any particle content and any abundances" is fine because it's stated under the hypothesis.
- **From the wild part: no.** The C-clause of `Hypothesis` is `density s (−τ) = density (conj s) τ`. That clause simply is "the pre-Bang branch is the antimatter image", written out species by species. The Result needs only that clause, the World's existing fact that charges flip sign under `conj`, and one reindexing of a finite sum over a bijection. So the Result is a near-restatement of what the hypothesis already says. Nothing physical is derived. Specific problems:
  - **Point 3 (net charge is zero at the Bang)** is just the C-clause at τ=0: n_s(0) = n_{conj s}(0). On top of that, a(0)=0, so a real FLRW model has infinite number densities at τ=0. The finite densities that let this be stated at all are a modelling artefact. The claim says nothing about real physics.
  - **Point 2 (comoving charge is mirror-even), the claimed "least obvious" result,** comes from a sign convention. Writing the scale factor as odd makes a³ negative before the Bang, which would mean a negative comoving volume, and that sign then cancels the C-flip. If you use |a|³, the comoving charge is odd, the opposite conclusion. In real physics this is just bookkeeping, and comoving charge conservation is standard anyway.
  - **Point 5** is a single line: N_B(−τ) = −N_B(τ).
  - **What's untouched:** the testable, wild content of BFT. That means the vacuum selected by CPT, the 4.8×10⁸ GeV right-handed-neutrino dark matter, and the neutrino-sector predictions. None of it is used or derived.
  - The entropy clause and the scale-factor clause (apart from the sign trick) do nothing.
- **Novelty: known.** That the whole universe (both branches together) is CPT-neutral and the pre-Bang side is the antimatter partner is the paper's starting premise. It isn't a new consequence. BFT describe the pre- and post-Bang universes as a universe/anti-universe pair, the post-Bang universe as the CPT image of the pre-Bang one, and connect this to the baryon asymmetry. I ran one search ("Boyle Finn Turok CPT-symmetric universe antimatter before big bang baryon asymmetry mirror scale factor odd"). It found the BFT papers but did not turn up the a(−τ) = −a(τ) convention, so I haven't confirmed that sign choice is theirs.
- **Verdict: don't keep.** It's a tautological unfolding of the formal hypothesis, and its one apparently non-obvious claim rests on a sign convention.

Sources:
- [arXiv:1803.08928 – CPT-Symmetric Universe](https://alphaxiv.org/abs/1803.08928)
- [PRL 121, 251301 (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:1803.08930 (long version)](https://arxiv.org/abs/1803.08930v2)
- [arXiv:2109.06204 (Boyle–Turok follow-up)](https://arxiv.org/pdf/2109.06204v1)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
