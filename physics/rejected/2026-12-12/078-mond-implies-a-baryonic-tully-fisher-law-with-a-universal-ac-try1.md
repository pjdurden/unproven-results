# MOND implies a baryonic Tully-Fisher law with a universal acceleration window

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [078-mond-implies-a-baryonic-tully-fisher-law-with-a-universal-ac-try1.lean](078-mond-implies-a-baryonic-tully-fisher-law-with-a-universal-ac-try1.lean)

## Result
Take any galaxy `i` in any world. Let `M` be the limit of its enclosed baryonic mass and `V` the limit of its rotation speed at large radius. Then

  1.0e-10 · G·M ≤ V⁴ ≤ 1.65e-10 · G·M   (SI units).

So the outer flat speed is set by the visible mass alone, through V⁴ ∝ M (the baryonic Tully-Fisher relation). The constant of proportionality, V⁴/(G M), is the same for every galaxy and must lie in [1.0e-10, 1.65e-10] m/s². This holds whatever the galaxy's size, mass profile or dark-matter distribution, within the 10% allowance.

## How it follows from the hypothesis
1. Fix a galaxy and take `a₀` from the hypothesis. `flat` gives a positive limit for the baryonic mass, and limits are unique, so `M > 0`. Hence `Mb i r > 0` for all large `r`.
2. The total Newtonian acceleration `g(r) = G (Mb+Md)/r²` tends to 0 from above as `r → ∞`. The squeeze is `0 ≤ g(r) ≤ G·(11/10)·Mb(r)·r⁻²`, which uses `Md ≤ Mb/10`. Positivity holds for large `r`.
3. Combining this with the deep-MOND limit gives `q(r) = law(g(r))/√(a₀ g(r)) → 1`, so `q(r)² → 1`.
4. Algebraic identity from `orbit`: for `r > 0`, `v⁴ = q(r)² · a₀ G (Mb+Md)`. The radius cancels, which is what makes the flat speed independent of `r`.
5. The dark-matter bound gives `Mb ≤ Mb+Md ≤ (11/10)Mb`. So eventually `q² a₀ G Mb ≤ v⁴ ≤ q² a₀ G (11/10) Mb`.
6. Passing to the limit in both inequalities gives `a₀ G M ≤ V⁴ ≤ (11/10) a₀ G M`.
7. With `1.0e-10 ≤ a₀ ≤ 1.5e-10`, this yields the stated window, since 1.1 × 1.5e-10 = 1.65e-10.

## Why the hypothesis is needed
In the Newtonian world `wNewt`, the flat curve comes from a dark halo that grows linearly with radius. There, `M = 1` and `V = √G`, so `V⁴/(G M) = G ≈ 6.67e-11`, which is below the window. The result fails. In general, without the deep-MOND law, the outer speed is controlled by the dark halo and not by `M`. Without the dark-matter bound, `Md` could change the ratio by any factor.

```lean
/-- Baryonic Tully-Fisher with a universal window: the asymptotic flat speed `V` and the
total baryonic mass `M` of every galaxy obey `1.0e-10 · G M ≤ V⁴ ≤ 1.65e-10 · G M`. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ, Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * (w.G * M) ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * (w.G * M)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH (fails).** The English says more than `Result`:
  - It says V⁴/(GM) "is the same for every galaxy." `Result` only bounds each galaxy's ratio inside [1.0e-10, 1.65e-10]. Within that window the ratio can differ between galaxies by up to 1.1× because each can carry a different dark-matter fraction (anything from 0 to 10%). That gives a universal window, not a universal constant.
  - It says "the outer flat speed is set by the visible mass alone." `Result` allows a dark-matter factor of up to 1.1.
  - "Take any galaxy in any world" reads as unconditional, but `Result` only holds under `Hypothesis`.
  - Smaller point: steps 1–2 of the sketch use M > 0 from `flat`, which only works because limits are unique. Lean has checked this, so I only note it.
- **FROM_WILD (passes).** The bound really depends on the deep-MOND limit `law x / √(a₀x) → 1` as x → 0⁺, which is the core of the hypothesis. It is also needed to make the radius cancel in v⁴ = q²·a₀·G·(Mb+Md). The dark-matter cap supplies the 1.1 factor. Neither is decorative. The `wNewt` counterexample, a linearly growing halo with V⁴/(GM) = G ≈ 6.67e-11 below the window, shows the modelling assumptions alone don't give the result. The window is just [a₀ min, 1.1 × a₀ max], so the numbers come straight from the inputs, but the step from them to the limit is real. The `Newton holds above a₀` and `law ≥ x` clauses are not used.
- **NOVELTY (known).** V_flat⁴ = G·M·a₀ is the baryonic Tully–Fisher relation. It is the textbook consequence of deep MOND, which Milgrom (1983) built a₀ to reproduce, and McGaugh et al. have tested it empirically since 2000. The only new part is the slack the 10% dark-matter cap adds to the bound, which is trivial. This is a formalisation of a known result, not a new finding. Keep it only as a sanity-check lemma, not as a discovery.
- **Search:** "MOND baryonic Tully-Fisher relation V^4 = G M a0 derivation Milgrom". It returned standard derivations and histories:
  - https://arxiv.org/pdf/1607.05103v1
  - https://ar5iv.labs.arxiv.org/html/1812.03490
  - https://arxiv.org/pdf/1405.1695.pdf
  - https://arxiv.org/pdf/2111.01700
  - https://web3.arxiv.org/pdf/2307.10228
  - https://arxiv.org/pdf/2312.08811
