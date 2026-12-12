# Under MOND, every galaxy's dark mass converges to a finite total

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [078-under-mond-every-galaxy-s-dark-mass-converges-to-a-finite-to-try2.lean](078-under-mond-every-galaxy-s-dark-mass-converges-to-a-finite-to-try2.lean)

## Result
Assume the MOND hypothesis holds. Then in every galaxy the enclosed dark mass `Md(r)` tends to a finite limit as `r → ∞`.

The hypothesis only limits dark mass at each radius to at most 10% of the baryonic mass there. On its own, that cap would still allow dark mass that keeps oscillating forever inside the band. Combined with flat rotation curves and the deep-MOND limit, the cap leaves no room for this: any leftover dark component must settle to a fixed total. The proof also finds the value of that total. Total enclosed mass tends to `V⁴/(a₀G)`, so dark mass tends to `V⁴/(a₀G) − M`.

## How it follows from the hypothesis
1. Fix a galaxy. By `flat`, `Mb(r) → M > 0` and `v(r) → V`. So for large `r`, `M/2 < Mb(r) < M+1`. The dark-matter cap `Md ≤ Mb/10` then gives `0 < T(r) := Mb(r)+Md(r) ≤ 2(M+1)`.
2. The Newtonian acceleration `g(r) = G·T(r)/r²` is positive and at most `2G(M+1)/r²`. By squeezing, `g(r) → 0⁺`.
3. Apply the deep-MOND limit along `g(r)`. This gives `q(r) := law(g)/√(a₀ g) → 1`.
4. From `orbit`, `v² = r·law(g)`. The clause `law x ≥ x` gives `law(g) > 0`. A polynomial identity using `q·√(a₀g) = law(g)`, `(√(a₀g))² = a₀g` and `g·r² = G·T` then gives `T·q²·a₀G = v⁴` exactly, so `T(r) = v(r)⁴ / (q(r)²·a₀G)` for large `r`.
5. The right-hand side tends to `V⁴/(a₀G)`, so `T(r)` does too.
6. Then `Md = T − Mb → V⁴/(a₀G) − M`.

## Why the hypothesis is needed
In the Newtonian world `wNewt`, flat curves come from a halo with `Md(r) = r`, which grows without bound. It has no finite limit, so the Result fails there. Only the deep-MOND law turns "flat curve with bounded baryons" into a statement that the total enclosed mass converges. The 10% cap keeps that total bounded, which is what makes the limit argument work.

```lean
/-- In every galaxy the enclosed dark mass tends to a finite limit at large radius:
each galaxy has a definite, finite total dark mass. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The headline, "every galaxy's dark mass converges to a finite total", is the same as the Lean `Result`: for each galaxy i there is a real D with Md i → D. But the English says more. It says the limit is V⁴/(a₀G) − M and that total enclosed mass tends to V⁴/(a₀G). `Result` contains neither statement; it only says that some limit exists. The "Why the hypothesis is needed" section also says that *only* the deep-MOND law makes the total mass converge. That isn't formalized, and it's false as a general claim: any law that makes the total mass converge would do. The English claims more than the result, so the match is not exact.
- **From the wild part.** The result really depends on the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺. The 10% dark-matter cap alone allows Md to oscillate inside [0, Mb/10]. If you drop the deep-MOND clause, an arbitrary monotone law with a slowly oscillating factor can keep v → V while Md never settles. In `wNewt`, Md = r grows without bound. So the hypothesis is used in a real way, not just for show. The clauses law x ≥ x and law(x)/x → 1 at large x hardly matter.
- **Physics content.** The proof is the asymptotic baryonic Tully–Fisher relation, M_total = V⁴/(G·a₀), minus Mb → M. The BTFR is Milgrom's original 1983 consequence of the deep-MOND law. The Lean `Result` keeps only the weakest part of it: that a limit exists, not what the limit is. The result is also physically empty. In a MOND world the "dark mass" is at most 10% and is ideally zero, so saying that it converges is a footnote. The interesting content, the specific V⁴/(a₀G) prediction, is in the prose but not in `Result`.
- **Novelty search.** Searched "MOND baryonic Tully-Fisher V^4 = G M a0 asymptotic flat rotation curve total mass Milgrom 1983". The deep-MOND limit giving v⁴ = G·M·a₀ from flat rotation curves is textbook material, e.g. [arXiv:0901.4935](https://arxiv.org/pdf/0901.4935), the [MOND review arXiv:2501.17006](https://arxiv.org/pdf/2501.17006), [arXiv:1802.10211](https://arxiv.org/pdf/1802.10211) and [arXiv:1107.2934](https://arxiv.org/pdf/1107.2934).
- **Verdict: don't keep it.** It's a weakened, renamed corollary of the well-known BTFR, and the English overstates what was proved.

Sources:
- [MOND and the dark baryons (arXiv:0901.4935)](https://arxiv.org/pdf/0901.4935)
- [Modified Newtonian Dynamics (MOND) (arXiv:2501.17006)](https://arxiv.org/pdf/2501.17006)
- [Theoretical implications of the galactic radial acceleration relation (arXiv:1802.10211)](https://arxiv.org/pdf/1802.10211)
- [The Baryonic Tully-Fisher Relation of Gas Rich Galaxies as a Test of LCDM and MOND (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
