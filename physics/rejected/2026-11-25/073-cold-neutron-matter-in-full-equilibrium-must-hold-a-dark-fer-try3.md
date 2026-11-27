# Cold neutron matter in full equilibrium must hold a dark Fermi sea, and a lone dark decay product outnumbers the neutrons

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [073-cold-neutron-matter-in-full-equilibrium-must-hold-a-dark-fer-try3.lean](073-cold-neutron-matter-in-full-equilibrium-must-hold-a-dark-fer-try3.lean)

## Result

Take cold degenerate neutron matter (ideal Fermi gases at zero temperature) with neutron Fermi momentum `kn > 0` and neutron chemical potential μ_n = √(m_n² + kn²). It is in equilibrium if four conditions hold:

- Every open decay channel of the neutron balances: the chemical potentials of the products sum to μ_n.
- Visible species have μ = Bμ_n − qμ_e, the usual beta equilibrium with freely escaping neutrinos.
- A filled Fermi sea of momentum k belongs to a fermion and has μ = √(m² + k²).
- A species with no Fermi sea has μ ≤ m. This covers every boson, condensed or not.

In every such equilibrium there is an open proton-free dark channel s with these properties:

1. **Energy.** The kinetic Fermi energies of the dark fermions in s, counted with multiplicity, sum to strictly more than the neutron's own, μ_n − m_n.
2. **A dark sea.** At least one dark fermion in s has a nonempty Fermi sea. A purely bosonic dark sector therefore admits no equilibrium at all.
3. **Dark majority.** If that fermion is the only dark particle in s (for example χγ or χe⁺e⁻), its Fermi momentum exceeds kn and its number density is strictly larger than the neutrons'.

This holds at every neutron density, however low, and for any dark masses the decay allows. It does not assume that dark particles carry baryon number, that the dark state contains a fermion, or that it contains only one particle.

## How it follows from the hypothesis

1. If no dark channel were open, the dark rate and branching would vanish, contradicting the bound 1/200 (`exists_dark`). So some dark channel s has positive rate and no proton.
2. Energy conservation makes every product of s lighter than the neutron. The proton is the only lighter visible baryon and is absent from s, so all visible products have B ≤ 0 (`vis_baryon`).
3. Each visible product therefore has μ ≤ −qμ_e. Each dark product has q = 0, and its μ is at most its mass plus its Fermi kinetic energy, the latter present only for fermions.
4. Summing over s, charge conservation removes the unknown μ_e. This gives μ_n ≤ (dark Fermi energy) + (total mass), and total mass < m_n gives claim 1.
5. Since μ_n ≥ m_n, the dark Fermi energy is positive. If every dark fermion sea in s were empty it would be zero, so one is filled. This is claim 2.
6. If i is the only dark product, steps 3 and 4 give μ_i ≥ μ_n, while m_i < m_n. So k_i² > kn². A fermion has at least two spin states, so its density is larger than the neutrons'. This is claim 3.

## Why the hypothesis is needed

With zero dark branching, the sample world has an explicit equilibrium: proton and electron seas with equal Fermi momentum 1000 MeV, matching neutrons, and an empty dark species. It has no open dark channel, so Result fails (`needs`). The theorem `nonvacuous` exhibits an equilibrium in a world where the hypothesis holds, so Result is not empty there. The argument uses the lower end of the one percent claim, through positivity of the dark rate.

```lean
/-- Relativistic energy at the Fermi surface. -/
def fermiEnergy (m k : ℝ) : ℝ := Real.sqrt (m ^ 2 + k ^ 2)

/-- Chemical potential of degenerate neutrons with Fermi momentum `kn`. -/
def neutronMu (kn : ℝ) : ℝ := fermiEnergy neutronMass kn

/-- Number density of a Fermi sea with spin degeneracy `g` and Fermi momentum `k`. -/
def seaDensity (g k : ℝ) : ℝ := g * k ^ 3 / (6 * Real.pi ^ 2)

/-- Cold ideal neutron matter in equilibrium with all open neutron decay channels.
`mu i` is the chemical potential of species `i`, and `k i` its Fermi momentum, which is
zero when the species has no Fermi sea (in particular for bosons). -/
structure World.ColdEquilibrium (w : World) (kn mue : ℝ) (mu k : Fin w.n → ℝ) : Prop where
  kn_pos : 0 < kn
  k_nonneg : ∀ i, 0 ≤ k i
  sea : ∀ i, 0 < k i → Odd (w.twoSpin i) ∧ mu i = fermiEnergy (w.mass i) (k i)
  empty : ∀ i, k i = 0 → mu i ≤ w.mass i
  visible : ∀ i, ¬ w.dark i →
    mu i = (w.baryon i : ℝ) * neutronMu kn - (w.charge i : ℝ) * mue
  balance : ∀ s, 0 < w.rate s → (s.map mu).sum = neutronMu kn

/-- Kinetic Fermi energy of a species if it is a dark fermion, and zero otherwise. -/
def World.darkSea (w : World) (k : Fin w.n → ℝ) : Fin w.n → ℝ :=
  Set.indicator {i | w.dark i ∧ Odd (w.twoSpin i)}
    (fun i => fermiEnergy (w.mass i) (k i) - w.mass i)

/-- Every equilibrium has an open proton-free dark channel whose dark fermions have total
Fermi kinetic energy above the neutron's, one of them with a filled sea; if it is the only
dark product, it is more abundant than the neutrons. -/
def Result (w : World) : Prop :=
  ∀ (kn mue : ℝ) (mu k : Fin w.n → ℝ), w.ColdEquilibrium kn mue mu k →
    ∃ s, 0 < w.rate s ∧ w.DarkDecay s ∧
      neutronMu kn - neutronMass < (s.map (w.darkSea k)).sum ∧
      ∃ i, i ∈ s ∧ w.dark i ∧ Odd (w.twoSpin i) ∧ 0 < k i ∧
        ∀ t : Multiset (Fin w.n), s = i ::ₘ t → (∀ j ∈ t, ¬ w.dark j) →
          kn < k i ∧
          seaDensity 2 kn < seaDensity ((w.twoSpin i : ℝ) + 1) (k i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH**
- The numbered claims agree with Lean.
  - The dark kinetic energies are summed with multiplicity, strictly above μ_n − m_n.
  - A filled dark fermion sea exists in s, so a purely bosonic dark sector has no equilibrium.
  - The majority clause is conditional on s = i ::ₘ t with no dark particle in t.
- Two caveats, which I did not count as failures:
  - The title ("a lone dark decay product outnumbers the neutrons") reads as covering any such channel. Result gives it only for the one existential s. The body says this correctly.
  - The Result paragraph does not list dark electric neutrality or the ideal-gas treatment of the dark sector as restrictions. They appear only in the setup and in step 3. Neutrality is essential to eliminating μ_e.

**FROM_WILD**
- The hypothesis is used once, to instantiate "some dark channel is open". Positive dark branching gives an s with rate s > 0 and DarkDecay s. Everything after that holds for every open dark channel in every World, with no appeal to Hypothesis:
  - conservation laws
  - the imposed balance condition Σμ = μ_n
  - m_products < m_n
  - monotonicity of √(m² + k²)
- The one percent plays no role. Neither 1/200 nor 3/200 enters except through "> 0", so a branching of 10⁻⁵⁰ gives the same theorem. No lifetime, rate or beam/bottle quantity appears in the conclusion.
- The conclusion contains "∃ s, 0 < rate s ∧ DarkDecay s", which is close to the hypothesis itself. The `needs` countermodel fails for exactly this reason: no open dark channel exists, so the existential is empty. It does not show that the physics depends on the one percent claim.
- The physical content sits in ColdEquilibrium, which assumes that every open channel is chemically balanced. Given balance and Σm < m_n, a lone dark fermion with μ_χ ≥ μ_n and m_χ < m_n has k_χ² ≥ μ_n² − m_χ² > k_n². That is one line of Fermi-gas algebra.
- The hypothesis entry itself lists "neutron stars can convert" as [derived in literature]. This Result is the zero-temperature ideal-gas version of that.
- In fairness, some open dark channel is needed. But it enters only in an instantiated way, which your rubric scores NO.

**NOVELTY**
The core is known. I did not find the exact general packaging: an arbitrary multiset of products, with a kinetic-energy sum inequality counted with multiplicity. That packaging is a direct bookkeeping extension. I read these papers through fetch summaries or search extracts, not line by line.
- **Baym, Beck, Geltenbort, Shelton**, https://arxiv.org/abs/1802.08282 (text via https://ar5iv.labs.arxiv.org/html/1802.08282). In equilibrium χ has the same chemical potential as the baryons. They compute k_χ = y k_b and n_χ = y³ n_b. Their non-relativistic formula reduces to y > 1 for free neutrons with m_χ < m_n. They also treat n → χφ, with μ_φ = 0 for a boson with no conserved charge, and multi-particle dark sectors. For interacting matter they find χ a minority (about 40% at m_χ = m_n near saturation density), so "dark majority" is a feature of the ideal-neutron model and not a statement about real neutron stars.
- **McKeen, Nelson, Reddy, Zhou**, https://arxiv.org/abs/1802.08244 (text via https://ar5iv.labs.arxiv.org/html/1802.08244). They give μ_χ = μ_B and k_F,χ = √(μ_B² − m_χ²). Inserting μ_B² = m_n² + k_n² gives k_χ > k_n immediately.
- **Cline and Cornell**, https://arxiv.org/abs/1803.04961 (text via https://ar5iv.labs.arxiv.org/html/1803.04961). Channel n → χA′, with chemical equilibrium in neutron stars.
- **"Scalar baryons in neutron stars"**, https://arxiv.org/abs/2608.10141. The search extract says a non-interacting boson causes runaway n → φ into a pressureless condensate unless m_φ > μ_B^max or the rates are too slow. This is the "purely bosonic dark sector admits no equilibrium" point.
- **Other related results**: https://arxiv.org/abs/2610.34234 (neutron to dark fermion conversion governed by chemical equilibrium) and https://arxiv.org/abs/2306.11349 (review).

Searches run:
1. Neutron dark decay equilibrium with μ_χ = μ_n and a dark Fermi sea more abundant than neutrons (Baym, McKeen, Motta).
2. Multi-particle or bosonic dark final states, neutron-star equilibrium, general chemical-potential theorem.
3. Lighter dark fermion with Fermi momentum above the neutron's, and n → χφ with a Bose condensate (extended search).

The direct PDF fetches of 1802.08282 and 1802.08244 were unreadable, so I used the ar5iv HTML for those.
