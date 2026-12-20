# Far out, a galaxy with the baryons of N equal galaxies shows only about 1/√N of their combined apparent dark matter

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.lean](078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.lean)
- Paper (preprint): [078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.pdf](078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.pdf) ([LaTeX source](078-far-out-a-galaxy-with-the-baryons-of-n-equal-galaxies-shows.tex)), DOI [10.5281/zenodo.25438888](https://doi.org/10.5281/zenodo.25438888)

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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I read this without compiling it. In short, it defines a class of models, a predicate `Hypothesis` and a predicate `Result`. It proves that some world satisfies `Hypothesis` and some world does not. **It proves nothing about `Result`.** There is no `Hypothesis w → Result w` in the snippet, and no claim that `Result` is true, false or satisfiable.

## 1. `World`

A `World` is any tuple of the following. The units exist only in comments.

- **`G`**: any real number > 0. It is not pinned to the physical value.
- **`Mb`, `Md`, `v`**: functions ℕ → ℝ → ℝ, with values ≥ 0 at every index and every real `r`, including `r ≤ 0`.
- **`law`**: one function ℝ → ℝ, shared by all galaxies and radii. It is weakly increasing with `law 0 = 0`, so it is ≥ 0 on positives and ≤ 0 on negatives. It need not be continuous or strictly increasing.
- **`orbit`**: for every `i` and every `r > 0`, `v² / r = law(G(Mb + Md)/r²)`. Nothing is required at `r ≤ 0`, so division by zero never matters here. The argument of `law` is always ≥ 0, so its values at negative inputs are physically irrelevant.
- **`flat`**: for every `i` there are `M > 0` and `V > 0`, depending on `i`, with `Mb i r → M` and `v i r → V` as `r → +∞`.

What this does not say:

- **"Enclosed mass" is not enforced.** `Mb` and `Md` need not be increasing in `r`, continuous, or zero at `r = 0`. Baryonic "total mass" means the limit at infinity, which could be smaller than the mass at some finite radius.
- **Dark mass need not converge or stay bounded.**
- **There are always infinitely many indices.** No world has finitely many galaxies or none, though they may all be identical.

## 2. `Hypothesis w`

There exists a real `a₀` with 1.0·10⁻¹⁰ ≤ `a₀` ≤ 1.5·10⁻¹⁰ (endpoints allowed) such that all of these hold:

1. For all `x > 0`, `x ≤ law x`. Equality is allowed.
2. `law x / x → 1` as `x → +∞`.
3. `law x / √(a₀x) → 1` as `x → 0` from strictly above.
4. For every `i` and every `r > 0`, `Md i r ≤ Mb i r / 10`. Exactly 10% is allowed. Where `Mb = 0`, this forces `Md = 0`, and then `orbit` forces `v = 0`.

No junk value matters. Limit 2 only concerns large `x`, limit 3 excludes `x = 0`, and the square root's argument is positive there. Nothing is said about `Md` at `r ≤ 0`.

Comparison with the docstring:

- **Uniqueness of `a₀` is correct.** Two values satisfying condition 3 must be equal.
- **"`a₀` is the transition scale" is not enforced.** Conditions 2 and 3 are pure limits with no rate. `law` may be exactly Newtonian down to accelerations far below `a₀`, or far from Newtonian well above it.
- **"Newton holds" at large `x` is only a ratio statement.** The difference `law x − x` may be unbounded, as it is in `wSat`.

An unstated consequence is that `V⁴ = a₀·G·lim(Mb + Md)` for each galaxy. `Md` must therefore converge, to a limit between 0 and `M/10`.

## 3. What is actually proved

**Constants:** `a0w = 1.2·10⁻¹⁰` and `Gw = 6.674·10⁻¹¹` are both positive.

**Helper lemmas:**
- **`orbitSat`, `orbitNewt`**: the orbit equations of the two example worlds, for `r > 0` only.
- **`flatSat`, `flatNewt`**: their speeds tend to `√√(a0w·Gw)` and `√Gw` respectively.
- **`limInfSat`, `limZeroSat`**: the law `x + √(a0w·x)` satisfies limits 2 and 3 with `a₀ = a0w`.

**`sat`: at least one world satisfies `Hypothesis`.** The witness is `wSat`:
- Every galaxy is the same 1 kg of baryons, enclosed at every radius including zero and negative ones, with zero dark matter.
- The law is `x + √(a0w·x)`. For `x < 0` the square root returns 0, so the law is just `x`.
- At `r = 0`, `Gw/0 = 0`, so the speed is the nonzero junk value `√√(a0w·Gw)`. For small negative `r`, the root's argument is negative and the speed is 0. Neither affects any constraint.

This is a consistency check, not evidence about real galaxies.

**`notAlways`: at least one world fails `Hypothesis`.** The witness is `wNewt`:
- The law is the identity, with 1 kg of baryons and `max(r, 0)` kg of dark mass. The total dark mass is infinite.
- At `r = 0` the speed is the junk-derived `√Gw`. For `−1 ≤ r < 0` it is 0.
- The proof uses only condition 4, at galaxy 0 and `r = 1`, where `1 ≤ 1/10` is false.
- `wNewt` also fails condition 3, but the code does not say so. The theorem does not say that every Newtonian world fails, nor that the four conditions are independent.

## 4. `apparentDark w i r`

This is the real number `r·v²/G − Mb`. Division is safe because `G > 0`.

- It is not truncated, so it can be negative. At `r = 0` it is `−Mb i 0`, and for `r < 0` it is ≤ 0.
- It includes any genuine dark mass. If `law = id`, it equals `Md` exactly for `r > 0`.

## 5. `Result w` (defined, never proved)

For every finite set `S` of distinct indices, every index `k`, every `m : ℕ → ℝ` and every real `s`, **if**

- `Mb i r → m i` as `r → ∞` for **every** natural `i`, not only those in `S ∪ {k}`,
- `m k = Σ_{i∈S} m i` exactly, and
- `m i ≤ s·m k` for each `i ∈ S`,

**then** there is a radius `R` such that for all `r ≥ R`, writing `A_i` for `apparentDark w i r`, all three strict inequalities hold:

- `0 < A_k`
- `A_k < 1.1·√s·Σ_{i∈S} A_i`
- `0.9·Σ_{i∈S} A_i < √|S|·A_k`

`R` may depend on `S`, `k`, `m` and `s`. No bound on it or uniformity is claimed. All galaxies are compared at the same `r`.

**Degenerate cases:**

- **`m` is not a free choice.** Limits are unique, so `m` must be the actual limiting masses. These exist and are positive by `flat`.
- **`S` empty:** this would require `m k = 0`, which is impossible, so the case is vacuous. The otherwise false `0 < 0` never arises.
- **`k ∈ S` is allowed.** Since all masses are positive, it forces `S = {k}` and `s ≥ 1`. The conclusion then reduces to `A_k > 0` at large `r`.
- **`s ≤ 0`:** contradicts the hypotheses, so `√` of a negative number is never used. In fact `s ≥ 1/|S|` is forced.
- **`s > 1` is allowed** despite the word "fraction". It only weakens the upper bound. The strongest case is `s = max m i / m k`.
- **`|S| = 1`, `S = {j}`:** this compares any two galaxies of exactly equal limiting mass.
- **`|S| ≥ 2`:** this matters only if some galaxy's mass exactly equals a sum of others. Nothing guarantees such a galaxy exists.

**How much content it has:**

- **`0 < A_k` holds in every `World`, with or without MOND.** `v → V > 0` and `Mb` has a finite limit, so `A_k` grows like `rV²/G`.
- **The other two inequalities are essentially about asymptotic speeds.** They compare `V_k²` with `Σ V_i²`. `Result` does not mention `a₀`, `law` or `Md`.
- **`Result` does not characterise MOND.** It is true in `wSat` and also in `wNewt`, where `Hypothesis` fails. All masses there are 1, which forces `|S| = 1`, and all galaxies are identical.
- **`Result` is not trivial.** It fails in a Newtonian world where two galaxies have equal baryonic mass but dark halos `r` and `2r`.
- **`Hypothesis w → Result w` does appear to be true on paper.** The 10% dark-matter allowance changes the ratios by at most `√1.1 ≈ 1.049`, which fits inside the 1.1 and 0.9 margins. The snippet neither states nor proves this.

## 6. Compilation caveat

As pasted, there is no import and no `noncomputable` marker. `wSat`, `wNewt` and `apparentDark` use real square roots or division, so they need a surrounding `noncomputable section` or equivalent.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The title, the three bullets and the numbers agree with `Result`. 0.9/√2 to 1.1/√2 gives 63.6% to 77.8%, and N = 100 gives 9% to 11%.
- "Sufficiently large radii" is the `∀ᶠ r`, and all galaxies are compared at the same r.
- Three remarks go beyond `Result`. They read as commentary, but should be trimmed or labelled as such:
  - **"Real collisionless dark matter would simply add up, giving 100%."** This is not in `Result`, and it is not true of every Newtonian `World`, where galaxy k's halo is unconstrained. It holds for a merger that keeps its halos, or for halos proportional to baryons as in `needs`.
  - **"Not a conserved stock" and "the same baryons show less of it when gathered."** `Result` compares different galaxies, each obeying its own isolated `orbit` law. It contains no process of gathering.
  - **Existence.** Nothing guarantees that a galaxy k with exactly the summed mass exists. The text should say "any galaxy k, if there is one".

**FROM_WILD**
- The two ratio bounds need the deep-MOND limit law(x) ~ √(a₀x), one a₀ shared by all galaxies, and the 10% cap on dark matter. Together these give a₀GM ≤ V⁴ ≤ 1.1a₀GM.
- The modelling assumptions alone do not give the bounds. A Newtonian world with halos proportional to baryons has additive apparent dark mass and violates the upper bound. The blind reader also found a Newtonian world where `Result` fails.
- The first conjunct, 0 < H_k, is not wild. It follows from `flat` alone in every `World`.
- The boost condition (law x ≥ x) and the Newtonian limit at large x are not used in the described argument. The numerical window for a₀ is not used either; only a₀ > 0 and its being common to all galaxies matter.
- The physics is thin. This is the baryonic Tully-Fisher relation (V⁴ = GMa₀) plus concavity of the square root and Cauchy-Schwarz. I count it as a real consequence, not a restatement, but a one-step one.
- `Result` would also hold in a dark-matter universe that obeyed that relation closely enough, so it does not uniquely test MOND.

**NOVELTY**
- I found no source stating the 1/√N ratio, the √s and 1/√N bounds, or the "N galaxies versus one of equal baryons" comparison. The ingredients are all published, so this is an unstated easy corollary, not a new physical insight. A MOND specialist would probably call it obvious.
- Searches covered phantom-mass non-additivity, mergers and 1/√N, subadditivity in groups, galaxy-galaxy lensing with √M halos, splitting a mass into N points, and mass-to-light ratios of merger remnants.
- Coverage was limited. I read search summaries and three papers through extracted quotes, not the full literature, so an explicit statement could exist elsewhere.

Closest sources:
- https://arxiv.org/abs/1212.2568 (Milgrom, "MOND laws of galactic dynamics"): gives V∞⁴ = MGa₀. It also says deep-MOND accelerations "scale as the square root of the mass" and "we cannot superpose accelerations produced by several mass distributions". This is the nearest precursor.
- https://arxiv.org/abs/2103.01142: appeared in the phantom-mass search. The results summary gives a phantom mass approaching √(Ma₀/G)·r at large distance, but did not clearly say which paper that came from. The 1/√N ratio follows from that formula in one line.
- https://arxiv.org/abs/1305.3516 and https://arxiv.org/abs/0810.2826: galaxy-galaxy lensing tests of the MOND scaling with baryonic mass. The second reports a slope of 0.74 ± 0.08 against MOND's 0.5.
- https://arxiv.org/abs/0705.4633: simulations of galaxy merging in MOND. I saw no 1/√N bookkeeping in the search excerpts.
- https://arxiv.org/abs/2604.10811: a necessary caveat. It says that for a given total baryonic mass, the same total phantom matter results within a fixed closed surface, whatever the graininess. So N galaxies seen from outside the whole group already show the reduced total. The 1/√N deficit appears only when N mutually isolated galaxies are measured one by one and then summed. The write-up should say this, because "gathering baryons destroys apparent dark matter" is misleading without it.

**Worth keeping?** Marginally, as a clean corollary that does depend on the hypothesis. Keep it only with the isolation caveat added and without any claim of deep novelty.
