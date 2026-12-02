# Under MOND a flat rotation curve rules out a growing dark halo: the dark mass converges

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [078-under-mond-a-flat-rotation-curve-rules-out-a-growing-dark-ha-try2.lean](078-under-mond-a-flat-rotation-curve-rules-out-a-growing-dark-ha-try2.lean)

## Result

In every galaxy the enclosed dark mass `Md i r` tends to a finite limit as `r → ∞`.

The hypothesis says only that dark matter is "little". Its 10% clause allows a dark mass that keeps oscillating between 0 and `Mb/10` and never settles. The proof does not use that clause at all. It uses only the modified law (`law x ≥ x` and the deep-MOND limit) together with the observed flat curves and finite baryonic mass. From these, the total dynamical mass `Mb + Md` must converge, and it converges to exactly `V⁴/(a₀ G)`. So whatever dark matter MOND leaves in a galaxy must have a definite finite total. A dark component that keeps growing or oscillating at large radii is impossible. In Newtonian dynamics, a slowly growing halo is precisely what produces a flat curve.

## How it follows from the hypothesis

Write `x(r) = G (Mb + Md)/r²` for the Newtonian acceleration from all enclosed mass.

1. **x(r) → 0 from above.** Eventually `Mb > M/2 > 0`, so `x(r) > 0`. The boost clause and `orbit` give `x(r) ≤ law(x(r)) = v²/r`. Since `v → V`, `v²/r → 0`, so `x(r) → 0` by squeezing. Together these give `x → 0` inside `(0, ∞)`.
2. **Deep-MOND limit along the galaxy.** Composing the clause `law(x)/√(a₀x) → 1` (as `x → 0⁺`) with step 1 gives `g(r) := law(x(r))/√(a₀ x(r)) → 1` as `r → ∞`.
3. **Exact algebraic inversion.** For large `r`, `orbit` gives `law(x(r)) = v²/r`. Then `√(a₀ x)² = a₀ G (Mb+Md)/r²`, and so `Mb + Md = v⁴ / (a₀ G g(r)²)`. This is lemma `massAlg`.
4. **The total mass converges.** The right side tends to `V⁴/(a₀ G · 1²)`, because `v → V` and `g → 1 ≠ 0`. So `Mb + Md → V⁴/(a₀ G)`.
5. **The dark mass converges.** `Md = (Mb + Md) − Mb → V⁴/(a₀ G) − M`.

The Newtonian-limit clause and the 10% dark-matter clause are never used.

## Why the hypothesis is needed

In the Newtonian world `wNewt` (`law = id`), every modelling assumption holds: flat curves, finite baryonic mass, the orbit law. There the flat curve is produced by the dark mass `Md r = max r 0`, which grows without bound, so it has no limit. The step that fails without MOND is step 3. With `law = id`, the orbit law gives `Mb + Md = v² r / G`, which grows linearly when `v` is flat. The deep-MOND limit `law x ~ √(a₀x)` is what turns `v⁴` into a mass instead of `v² r`.

```lean
/-- In every galaxy the enclosed dark mass has a finite limit at large radius:
no growing (or forever oscillating) dark halo. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline says that in every galaxy the enclosed dark mass tends to a finite limit. That is exactly `Result`: `∀ i, ∃ D, Tendsto (Md i) atTop (nhds D)`. Saying this rules out "growing or oscillating" halos is just what non-convergence would mean, so it adds nothing. The English also claims the limit is exactly `V⁴/(a₀G) − M`. `Result` does not say that, but the claim only appears in the proof sketch, not in the headline. I counted it as commentary, not as an overclaim. A strict referee could still mark the prose down for it.
- **FROM_WILD.** Convergence really does depend on the deep-MOND clause (`law x / √(a₀x) → 1` as x → 0⁺). The 10% clause plus converging `Mb` only bounds `Md`. It does not make `Md` converge, so the result is not hiding inside the "little dark matter" clause. `wNewt` shows the deep-MOND clause is necessary: there `law = id`, and a flat curve forces `Mb + Md ~ v² r / G` to grow without bound. The argument (squeeze x → 0, then invert `v⁴ = a₀ G (Mb+Md) g²`) is short, but it uses the wild part in an essential way, not as decoration. One hostile caveat: the conclusion is about dark matter that MOND says is negligible anyway. Physically it is a weak corollary. Its real content is that the dynamical mass `Mb + Md` converges.
- **NOVELTY.** This is the asymptotic baryonic Tully–Fisher relation `V∞⁴ = G M a₀`, which Milgrom himself derived in 1983. In MOND, a flat rotation curve means the total dynamical mass is finite and fixed by `V⁴/(G a₀)`. Phrasing it as "the dark component converges" is a trivial rewording of that textbook result: dynamical mass converges and baryonic mass converges, so the difference converges.
- **Verdict.** It is a correct formalisation of a classic MOND prediction, but nothing new. It is worth keeping only as a sanity-check theorem, not as a finding.
- **Search:** "MOND asymptotic flat rotation curve V^4 = G M a0 baryonic Tully-Fisher finite total mass Milgrom 1983". The results credit `V∞⁴ = MGa₀` to Milgrom (1983b) and derive it from `g = √(g_N a₀)`. They were all secondary sources; I did not find the 1983 paper itself.

Sources:
- [Milgrom, The MOND paradigm (arXiv:0801.3133)](https://arxiv.org/pdf/0801.3133)
- [Famaey & McGaugh, MOND review (arXiv:1112.3960)](https://arxiv.org/pdf/1112.3960)
- [Sanders & McGaugh, MOND and its implications (astro-ph/0106558)](https://arxiv.org/pdf/astro-ph/0106558)
- [MOND review (arXiv:2501.17006)](https://arxiv.org/pdf/2501.17006)
- [MOG and mass-discrepancy baryonic relation (arXiv:1610.06909)](https://arxiv.org/pdf/1610.06909)
