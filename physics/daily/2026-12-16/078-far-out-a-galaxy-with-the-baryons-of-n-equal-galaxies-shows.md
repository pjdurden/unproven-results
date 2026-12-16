# Far out, a galaxy with the baryons of N equal galaxies shows only about 1/√N of their combined apparent dark matter

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human
- Lean: [078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.lean](078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.lean)

## Result

An observer who trusts Newton assigns each galaxy an apparent dark mass inside radius r: H(r) = r v(r)²/G − M_b(r). This is the mass needed to explain the rotation speed, minus the baryons.

Take any finite collection S of N galaxies, and any galaxy k whose total baryonic mass equals the sum of theirs. Suppose no member of S holds more than a fraction s of that total. Then at all sufficiently large radii:

- H_k(r) > 0, so the observer does infer dark matter in galaxy k.
- H_k(r) < 1.1 √s · Σ H_i(r).
- H_k(r) > (0.9/√N) · Σ H_i(r).

For N equal galaxies, s = 1/N, so the two bounds give H_k/ΣH_i = 1/√N to within ten percent.

- **Two equal galaxies:** the combined galaxy shows between 63% and 78% of their summed apparent dark mass.
- **One hundred equal dwarfs:** the combined galaxy shows between 9% and 11%.

Real collisionless dark matter would simply add up, giving 100% in both cases. Under the hypothesis, apparent dark matter is therefore not a conserved stock. The same baryons show less of it when gathered into fewer galaxies, and the remaining fraction tends to zero as N grows.

This compares galaxies of matching baryonic mass. It applies to a merger if the baryons are retained and the remnant has settled into rotational support. It does not model the collision itself.

## How it follows from the hypothesis

1. **Low accelerations are reached (`btfr`).** Baryonic mass is finite and dark mass is at most a tenth of it. The Newtonian acceleration x = G(M_b + M_d)/r² is therefore positive and tends to 0 at large r.
2. **Deep-MOND limit (`keyAlg`, `btfr`).** Put q = law(x)/√(a₀x), which tends to 1. The orbit equation gives v⁴ = q² a₀G(M_b + M_d) exactly, because the radius cancels.
3. **Bracketing the flat speed (`btfr`).** The dark-mass cap and the limit r → ∞ give a₀GM ≤ V⁴ ≤ 1.1 a₀GM for every galaxy, with the same a₀.
4. **Upper bound (`mergeBounds`).** Write W = V² and K = a₀G. Since M_i ≤ sM_k, K M_i ≤ √(sKM_k) W_i. Summing over S gives √(KM_k) ≤ √s ΣW_i. Also W_k² ≤ 1.1 KM_k, so W_k < 1.1√(KM_k). Together, W_k < 1.1√s ΣW_i.
5. **Lower bound (`mergeBounds`).** Cauchy-Schwarz gives (ΣW_i)² ≤ N ΣW_i² ≤ 1.1 N K M_k ≤ 1.1 N W_k². Since 0.81 × 1.1 < 1, 0.9 ΣW_i < √N W_k.
6. **Return to apparent dark mass (`darkAlg`, `sumTendsto`, `main`).** For r > 0, H_i(r) = (r/G)(v_i² − G M_b/r), and the bracket tends to V_i². Finite sums of the brackets converge to the sums of the limits. The strict inequalities between limits therefore hold at all large radii, and multiplying by r/G > 0 gives the result.

## Why the hypothesis is needed

`needs` builds a world that meets every modelling assumption, including flat rotation curves, but has Newtonian gravity and real dark halos. Each galaxy has a halo proportional to its baryonic mass. Four galaxies of unit mass are compared with one of mass four.

The apparent dark masses there are exactly additive: H_k = 4r and ΣH_i = 4r. The Result would require 4r < 0.55 · 4r, which is false.

The shortfall comes from the square-root response at low acceleration, with one a₀ shared by all galaxies, together with the near absence of real dark matter. Flat rotation curves alone do not give it.

```lean
/-- The dark mass that a Newtonian observer infers inside radius `r` of galaxy `i`:
the mass `r v² / G` required by the rotation speed, minus the baryonic mass. -/
def apparentDark (w : World) (i : ℕ) (r : ℝ) : ℝ :=
  r * (w.v i r) ^ 2 / w.G - w.Mb i r

/-- Let galaxy `k` have the same total baryonic mass as a finite collection `S` of galaxies
together, each of which holds at most a fraction `s` of that total. Then at all large radii
the apparent dark mass of `k` is positive, is below `1.1 √s` times the summed apparent dark
mass of the collection, and is above `0.9 / √N` times that sum, with `N` the size of `S`. -/
def Result (w : World) : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ) (m : ℕ → ℝ) (s : ℝ),
    (∀ i, Filter.Tendsto (w.Mb i) Filter.atTop (nhds (m i))) →
    m k = ∑ i ∈ S, m i →
    (∀ i ∈ S, m i ≤ s * m k) →
    ∀ᶠ r : ℝ in Filter.atTop,
      0 < apparentDark w k r ∧
      apparentDark w k r < 11 / 10 * Real.sqrt s * ∑ i ∈ S, apparentDark w i r ∧
      9 / 10 * ∑ i ∈ S, apparentDark w i r
        < Real.sqrt (S.card : ℝ) * apparentDark w k r
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match**
- The three bullets are exactly the three conjuncts of `Result`, with the same constants (1.1√s and 0.9/√N) and the same "at all sufficiently large radii".
- With N equal galaxies, s = 1/N. This gives 0.636 to 0.778 for N = 2 and 0.09 to 0.11 for N = 100, as claimed.
- The headline's "about 1/√N" is fair, because it is tied to equal galaxies and large radius.
- The text correctly says that it compares galaxies of matching baryonic mass and does not model a merger.
- These points are loose but not disqualifying:
  - "Real collisionless dark matter would simply add up, giving 100%" is commentary, not part of `Result`. It holds for mass-conserving mergers or for halos proportional to baryons. It does not hold for arbitrary ΛCDM galaxies matched on baryonic mass, because their halo-to-baryon ratio varies. This should be reworded if kept.
  - "Tends to zero as N grows" is a corollary. The radius beyond which the bounds hold may depend on the collection, so it is not uniform in N.
  - The result covers isolated systems only. The external field effect, which truncates phantom halos in real MOND, is absent from the model. "All sufficiently large radii" is therefore an idealisation.

**From the wild part**
- The modelling assumptions alone do not give the result. The Newtonian world with halos proportional to baryons has flat curves and exactly additive apparent mass, so it violates the upper bound.
- Two wild clauses do real work:
  - The deep-MOND limit law(x) ~ √(a₀x), with one a₀ for all galaxies, gives V⁴ ≈ a₀GM.
  - The 10% cap on dark mass ties V to the baryons. Without it, arbitrary halos break both bounds.
- Three parts of the hypothesis are idle: the numerical window for a₀, the Newtonian limit at high acceleration, and law(x) ≥ x. The result tests the deep-MOND scaling plus the absence of dark matter, not the value of a₀.
- It is not a restatement. The hypothesis concerns a one-variable response function and a mass cap, while the result is a many-galaxy inequality on inferred mass.
- It is shallow, though. Once the baryonic Tully-Fisher relation is in hand (textbook MOND), H ≈ r√(a₀M/G), and the rest is concavity of the square root plus Cauchy-Schwarz. An expert would call it a short corollary.

**Novelty**
I ran six searches and tried two page fetches. They covered phantom mass scaling as √M_b, non-additivity of phantom halos, merger remnants, the Tully-Fisher relation under mergers, the deep-MOND two-body force, and galaxy pairs and groups. I did not find the 1/√N statement, the √s bound, or an explicit "apparent dark mass is not conserved when baryons are combined" claim.

The closest prior work contains the ingredients:
- https://arxiv.org/html/2408.02725 (also A&A 2024): lensing by pairs of point masses in QUMOND. According to the search summary, it says that summing single-galaxy phantom halos is inconsistent with MOND, and that the pair's phantom density can fall below the sum. This is the nearest in idea, but it concerns the geometry of pairs and the external field, not a matched-baryon scaling law.
- https://arxiv.org/html/2202.13766: isolated galaxy pairs. The search for Milgrom's deep-MOND two-body force, (2/3)(Ga₀)^{1/2} r⁻¹[(m₁+m₂)^{3/2} − m₁^{3/2} − m₂^{3/2}], returned this paper and confirmed the formula, but did not say which result it came from. The formula reflects the same non-additivity.
- https://iopscience.iop.org/article/10.3847/1538-4357/ac273d: phantom halos of the Local Volume. It finds a power-law relation between stellar and phantom halo mass, and says galaxies cannot be treated in isolation because MOND is nonlinear.
- https://arxiv.org/pdf/0908.3480 and https://pmc.ncbi.nlm.nih.gov/articles/PMC5255531/: general phantom dark matter and MOND background.
- https://ned.ipac.caltech.edu/level5/March16/Combes/Combes2.html: MOND mergers, covering timescales and remnants. No apparent-mass scaling turned up there.

Limits of the search: I worked mainly from search summaries rather than full papers. The fetch of Milgrom's review (https://arxiv.org/pdf/0801.3133) returned unreadable text, and the Local Volume paper was only partly read. NOT FOUND therefore means no explicit statement turned up. Because the derivation is so short, the result may well exist as a passing remark or be regarded as folklore.

**Worth keeping?** Yes, as a modest but genuine consequence. It is clean, quantitative, dependent on the wild clauses, and contrasts with conserved halos. It should be presented as a corollary of the MOND Tully-Fisher relation, not as a deep new prediction.
