# With 10^32 species, every isolated black hole below about 3.6e24 g evaporates within the age of the universe, while those above about 1.8e25 g survive

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [071-with-10-32-species-every-isolated-black-hole-below-about-3-6-try1.lean](071-with-10-32-species-every-isolated-black-hole-below-about-3-6-try1.lean)

## Result

Take an isolated, non-rotating black hole of initial mass m0 that radiates as an ideal black body into all N species. Natural units are used, with masses in GeV and times in 1/GeV. The age of the universe is 6.6e41 GeV^-1, about 13.8 billion years. Then:

1. **Extinction.** No black hole born with m0 ≤ 2e48 GeV (about 3.6e24 g, roughly four times the mass of Ceres) can still exist after the age of the universe. No positive mass history obeying the evaporation law lasts that long.
2. **Survival.** Every black hole born with m0 ≥ 1e49 GeV (about 1.8e25 g, roughly a quarter of the Moon's mass) does still exist.

The extinct range contains the whole asteroid-mass window, roughly 1e17 to 1e22 g, where primordial black holes are usually considered still viable as all of the dark matter. A claim about TeV-scale quantum gravity therefore removes a dark matter candidate with macroscopic mass.

The radiation law is part of the definitions in `Result`:
- Temperature is M_P^2/(8πm) and horizon area is 16πm^2/M_P^4.
- Each species radiates with the two-polarization Stefan-Boltzmann constant π^2/60.

Physically, this means each species includes a two-polarization particle light enough to be emitted, such as the photon of each hidden Standard Model copy. Greybody corrections and accretion are ignored.

## How it follows from the hypothesis

1. **Power law** (`power_eq`). Multiplying area, T^4 and N gives 3 m^2 P(m) = K, where K = N M_P^4/(5120π) does not depend on m.
2. **Cubic decay** (`cube_law`). Along any evaporation history, m(t)^3 + K t has zero derivative. The mean value theorem then gives m(T)^3 + K T = m(0)^3.
3. **Exact survival criterion** (`survives_iff`). A hole survives to time T if and only if K T < m0^3. The forward direction uses step 2 and m(T) > 0. The converse constructs the history m(t) = (m0^3 - K t)^(1/3) and checks that it solves the evaporation equation.
4. **Criterion at the cosmic age** (`survives_age_iff`). Inserting M_P = 1.22e19 GeV turns the criterion into an inequality between N and m0^3.
5. **Use of the wild claim** (`main`). N ≥ 1e31 gives K T of at least about 9.07e144, which exceeds (2e48)^3 = 8e144, so light holes are gone. N ≤ 1e33 gives K T of at most about 9.10e146, which is below (1e49)^3 = 1e147, so heavy holes survive.

## Why the hypothesis is needed

With one species, the same law gives a critical mass of only about 4.5e37 GeV, or 8e13 g. A hole of 2e48 GeV then survives easily and the extinction clause fails. This is `needs`.

The dependence is also nearly reversible. The theorem `almost_reverse` shows that `Result` forces 8e30 ≤ N ≤ 1.2e33, which is the hypothesis range up to about 20 percent at each end. The fate of these black holes therefore measures the number of species.

```lean
/-- Hawking temperature of a black hole of mass `m`, in GeV. -/
def hawkingTemp (w : World) (m : ℝ) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * m)

/-- Horizon area of a Schwarzschild black hole of mass `m`, in GeV^-2. -/
def horizonArea (w : World) (m : ℝ) : ℝ :=
  16 * Real.pi * m ^ 2 / w.planckMass ^ 4

/-- Total black body power radiated into all species, each with two polarizations. -/
def hawkingPower (w : World) (m : ℝ) : ℝ :=
  (w.numSpecies : ℝ) * (Real.pi ^ 2 / 60) * horizonArea w m * hawkingTemp w m ^ 4

/-- A black hole of initial mass `m0` still has positive mass up to time `T`,
while losing mass at the rate given by its Hawking power. -/
def Survives (w : World) (m0 T : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, m 0 = m0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
    0 < m t ∧ HasDerivWithinAt m (-(hawkingPower w (m t))) (Set.Icc (0 : ℝ) T) t

/-- Age of the universe, about 13.8 billion years, in GeV^-1. -/
def cosmicAge : ℝ := 66 * 10 ^ 40

/-- Black holes born at or below 2e48 GeV (about 3.6e24 g) are all gone today,
and those born at or above 1e49 GeV (about 1.8e25 g) are all still present. -/
def Result (w : World) : Prop :=
  (∀ m0 : ℝ, 0 < m0 → m0 ≤ 2 * 10 ^ 48 → ¬ Survives w m0 cosmicAge) ∧
  (∀ m0 : ℝ, 10 ^ 49 ≤ m0 → Survives w m0 cosmicAge)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Overall: not worth keeping as a new result.** The authors of the hypothesis already published this consequence.

**MATCH**
- The two numbered claims are the two clauses of `Result`, with the same thresholds and cosmic age. The unit conversions are right: 2e48 GeV ≈ 3.6e24 g and 1e49 GeV ≈ 1.8e25 g.
- The radiation law is disclosed: an ideal black body, two polarizations per species, no greybody factors and no accretion.
- The dark matter sentence is commentary, not part of `Result`. "A claim about TeV-scale quantum gravity therefore removes a dark matter candidate" is too strong. The work is done by about 1e32 effectively massless species, not by the TeV cutoff, and `cutoff` and `bhThreshold` never appear in `Result`.
- The headline should say "light species". At 2e48 GeV the Hawking temperature is only about 3 meV, so species heavier than that are not efficiently emitted there. The hypothesis says nothing about species masses. That assumption enters only through `hawkingPower`, though the English does admit it.

**FROM_WILD**
- The extinction clause needs the lower bound on N. With N = 1 the critical mass is about 8e13 g, so the clause fails.
- The survival clause needs the upper bound on N.
- This is a weak YES. The argument puts N into the textbook lifetime t = 5120π M³/(N M_P⁴). `almost_reverse` shows that `Result` is nearly the hypothesis range for N rewritten as a mass range. It also depends on the added light-species assumption.

**NOVELTY**
- **Direct hit:** Dvali and Redi, "Phenomenology of 10^32 Dark Sectors" (2009), Sec. 3.1. They argue that 10^32 exactly massless photons make astrophysical black holes evaporate 10^32 times faster. They then say: "This brings the mass of the smallest primordial BHs that could survive till today, to approximately 10^26 g."
  - This is the same mechanism, the same N and the same observable.
  - The submission gets about 1e25 g, with explicit prefactors and a two-sided bracket. That refines a published order-of-magnitude estimate and is not a new prediction.
  - https://arxiv.org/abs/0905.1709 (read at https://ar5iv.labs.arxiv.org/html/0905.1709)
- **Related:** the idea that many hidden species speed up evaporation and change primordial black hole limits also appears in:
  - "Primordial Black Holes and a Large Hidden Sector": https://arxiv.org/abs/1007.2919
  - "Black Hole Evaporation Beyond the Standard Model of Particle Physics", which includes many-copy and N-naturalness cases: https://arxiv.org/abs/2210.02805
  - A paper on primordial black hole dark matter with extra species, including N = 10^32, and memory burden: https://arxiv.org/abs/2506.14871
- **Not found:** the exact 2e48 and 1e49 GeV bracket, or an explicit statement that N = 10^32 closes the asteroid-mass window. The second follows at once from the published 10^26 g figure.
- **Searches:**
  - primordial black hole evaporation with 10^32 species (Dvali–Redi)
  - hidden species and the asteroid-mass window
  - the lifetime M³/(N M_P⁴) compared with the age of the universe
  - N-naturalness or Standard Model copies and the critical surviving mass
- **How it was checked:** the quotation came from an automated text extraction of the ar5iv page. The arXiv PDFs of 0905.1709 and 0710.4344 were not readable with my tools, so I did not check the wording against the PDF.
