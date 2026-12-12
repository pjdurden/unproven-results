# Under MOND, one universal floor bounds every galaxy's rotation speed at every radius by its enclosed baryonic mass

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [078-under-mond-one-universal-floor-bounds-every-galaxy-s-rotatio-try3.lean](078-under-mond-one-universal-floor-bounds-every-galaxy-s-rotatio-try3.lean)

## Result

Take any world that satisfies the MOND hypothesis. Then there is one constant `k > 0` that works for every galaxy `i` and every radius `r > 0`:

  `k · G · Mb_i(r) ≤ v_i(r)^4`.

This holds at every radius, not only in the asymptotic flat part of the curve. The same constant covers the whole universe of galaxies, so a rotating system with a lot of baryons can never spin slowly anywhere. In a MOND world, an isolated rotating galaxy cannot be arbitrarily dark-matter deficient, in the sense of turning far more slowly than its enclosed baryons dictate. With Newtonian dynamics plus dark halos, such systems are allowed.

## How it follows from the hypothesis

1. **A global lower bound on the response law (`law_floor`).** Three clauses of the hypothesis combine here: the boost `x ≤ law x`, the deep-MOND limit `law x / √(a₀x) → 1` as `x → 0⁺`, and `a₀ > 0`. From the limit there is an `ε > 0` with `law x > ½√(a₀x)` for `0 < x < ε`. For `x ≥ ε`, use `√(a₀x) ≤ a₀ + x` together with `ε(a₀ + x) ≤ x(ε + a₀)`. This gives `(ε/(ε+a₀))·√(a₀x) ≤ x ≤ law x`. So with `c = min(½, ε/(ε+a₀))` we get `c·√(a₀x) ≤ law x` for every `x > 0`, uniformly across all accelerations, including the intermediate regime that the limits do not control.
2. **Dark matter can only help.** Since `Md ≥ 0`, the Newtonian acceleration from baryons alone, `g_b = G·Mb/r²`, is at most the full `G(Mb+Md)/r²`. `law` is monotone, so `law(g_b) ≤ law(G(Mb+Md)/r²)`.
3. **Orbit equation.** `orbit` gives `v² = law(G(Mb+Md)/r²)·r ≥ c·√(a₀ g_b)·r`.
4. **Square both sides.** Both sides are nonnegative, so `v⁴ ≥ c²·(a₀ g_b)·r² = c²·a₀·G·Mb`. Take `k = c²a₀`. If `Mb = 0` at some radius, the bound holds trivially.

## Why the hypothesis is needed

`needs` uses a Newtonian world (`law = id`) where galaxy `n` has baryonic mass `n+1` and a dark halo `Md = r`. Every galaxy has finite baryonic mass and a flat rotation curve, `v² = G(n+1)/r + G → G`, so all the observational inputs hold. At radius `r = n+1` the speed is `v⁴ = 4G²`, while `G·Mb = G(n+1)` grows without bound. Any proposed `k` therefore fails once `n > 4G/k`. Under Newtonian dynamics the rotation speed is not tied to enclosed baryons by any universal constant.

The step that breaks is step 1. It needs both the boost and the deep-MOND square-root limit to turn a weak Newtonian acceleration into an observed one of order `√(a₀ g_b)`. Dropping either clause lets `law` be too weak at some accelerations, and the floor fails.

```lean
/-- Universal baryonic floor on rotation: a single constant `k > 0` such that in every
galaxy, at every radius, the fourth power of the rotation speed is at least
`k · G · (enclosed baryonic mass)`. -/
def Result (w : World) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ i : ℕ, ∀ r : ℝ, 0 < r → k * w.G * w.Mb i r ≤ (w.v i r) ^ 4
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Verdict: not worth keeping.** The result depends on the hypothesis but is a weaker, constant-free form of the baryonic Tully–Fisher relation, `V⁴ = G·M·a₀`. That relation is the best-known consequence of MOND and goes back to Milgrom (1983).

**1. Match.** `Result` says there is one `k > 0` such that `k·G·Mb_i(r) ≤ v_i(r)^4` for every galaxy `i` and every radius `r > 0`. The English headline and statement say the same thing. Some of the prose goes further than what was formalized:
- "cannot be arbitrarily dark-matter deficient" is interpretation, not part of `Result`.
- The claim that "dropping either clause" (the boost or the square-root limit) makes the floor fail is not proved. Only the Newtonian counterexample (`needs`) is cited, and that theorem is not in the text I was given.

None of this adds to the formal claim, so MATCH is YES.

**2. Does it rest on the wild part?** Yes, but only on part of it.
- **Clauses that do the work:** the boost (`x ≤ law x`), the deep-MOND limit (`law x ~ √(a₀x)` as `x → 0⁺`), and `a₀ > 0`. Together they give `law x ≥ c·√(a₀x)` for all `x > 0`. A pure-Newton world with dark halos breaks the result, so the dependence is real.
- **Clauses that do nothing:**
  - The "little or no dark matter" clause (`Md ≤ Mb/10`) is never used. The proof only needs `Md ≥ 0`, which is a modelling assumption. So the half of the hypothesis that says "most of the dark matter is a mistake" is decorative.
  - The Newtonian limit at large `x` and the `[1.0, 1.5]·10⁻¹⁰` window for `a₀` are also unused, apart from `a₀ > 0`.
- **Size of the step:** once you have `law x ≥ c·√(a₀x)`, the result is one line: `v⁴ ≥ c²·a₀·G·Mb`. Making the bound hold uniformly through the intermediate regime is a routine compactness-style patch. This is close to a restatement of the deep-MOND square-root law.

**3. Novelty.** The deep-MOND rotation law `V⁴ = G·M·a₀` comes from Milgrom 1983 and is the standard MOND prediction for the flat part of rotation curves. The sources I found state it only at large radius; none states it as a lower bound at every radius. The all-radii inequality is still an immediate consequence of MOND's interpolating functions (Milgrom's g ≳ √(a₀·g_N)). It is folklore, not new. A sharper version with the true constant, `k = a₀` up to how the interpolating function behaves, is what the literature effectively already uses.

Search: "MOND baryonic Tully-Fisher V^4 = G M a0 lower bound rotation speed all radii Milgrom"

Sources:
- [The MOND paradigm (Milgrom, arXiv:0801.3133)](https://arxiv.org/pdf/0801.3133)
- [BTFR of gas-rich galaxies as a test of ΛCDM and MOND (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
- [ar5iv 0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
- [arXiv:1405.1695](https://arxiv.org/pdf/1405.1695.pdf)
- [arXiv:2101.01537 (SPARC BTFR)](https://arxiv.org/pdf/2101.01537)
- [arXiv:1704.00780](https://arxiv.org/pdf/1704.00780)
