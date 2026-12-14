# MOND truncates dark halos: in every galaxy the enclosed dark mass converges to a finite limit

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [078-mond-truncates-dark-halos-in-every-galaxy-the-enclosed-dark-try2.lean](078-mond-truncates-dark-halos-in-every-galaxy-the-enclosed-dark-try2.lean)

## Result
Take a world where the MOND hypothesis holds. In every galaxy, the enclosed dark mass `Md i r` converges to a finite, nonnegative limit `D` as the radius `r` goes to infinity. So any dark component has a finite total mass. An extended halo, such as an isothermal halo with `M(r) ∝ r`, cannot exist.

The proof never uses the "little dark matter" clause `Md ≤ Mb/10`. It also never uses the Newtonian limit at high acceleration or the numerical window for `a₀`. The truncation comes from the deep-MOND law alone: `law x ~ √(a₀ x)` as `x → 0⁺`, together with `law x ≥ x`. The 10% clause only bounds `Md`, and a bounded function can still oscillate without converging. The proof also gives the limit exactly: `D = V⁴/(a₀ G) − M`.

## How it follows from the hypothesis
1. Let `x(r) = G (Mb + Md)/r²` be the Newtonian acceleration from all enclosed mass. `Mb → M > 0` and `Md ≥ 0`, so for large `r` we have `r > 0` and `x(r) > 0` (`ev_pos`).
2. The orbit equation gives `law(x(r)) = v²/r`. The boost condition `x ≤ law x` then gives `0 < x(r) ≤ v(r)²/r`. Since `v → V`, `v²/r → 0`. By squeezing, `x(r) → 0` from above (`hx0`, `hxw`).
3. Apply the deep-MOND limit along this path: `q(r) := law(x(r))/√(a₀ x(r)) → 1` (`hq`).
4. Algebra (`key`): `law(x) = v²/r > 0` forces `v ≠ 0`. Then `v²/q = √(a₀ x)·r`, and squaring gives `(v²/q)²/(a₀ G) = Mb + Md`.
5. The left side tends to `(V²/1)²/(a₀ G)`. So the total enclosed mass `Mb + Md` converges (`hT`). Subtracting the convergent `Mb` shows that `Md` converges to `V⁴/(a₀G) − M`. The limit is `≥ 0` because `Md ≥ 0` (`hD`).

## Why the hypothesis is needed
In the Newtonian world `wNewt` (`law = id`), the flat curve comes from a halo with `Md(r) = max r 0`. That halo grows without bound, so it has no finite limit, and `Result` fails (`needs`). Under Newton's law, a flat curve actually requires enclosed mass that grows linearly with radius. The step that rules this out is the square-root response at low acceleration.

```lean
/-- Finite dark halos: in every galaxy the enclosed dark mass converges, as the radius
goes to infinity, to a finite nonnegative limit. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧ Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says. For every galaxy i there is a D ≥ 0 with Md i r → D as r → ∞. "Finite halo" and "isothermal M ∝ r halo excluded" follow directly from convergence. The extra statement D = V⁴/(a₀G) − M is described as a by-product of the proof, not as part of the theorem. That is accurate given steps 4–5, so it doesn't overclaim. The note that the 10% clause is unused is also correct: boundedness does not give convergence.
- **From the wild part.** The proof uses the deep-MOND asymptotic law(x) ~ √(a₀x) as x → 0⁺ in an essential way, together with the boost x ≤ law(x), which pushes x(r) → 0. The modelling assumptions alone (orbit + flat + monotone law) don't give the result: `wNewt` is a valid World where `Result` fails. So the result depends on the non-Newtonian low-acceleration response, which is the wild part. Two caveats for a hostile referee:
  - The physics is a one-line consequence of the deep-MOND law. Flat V with law ≈ √(a₀ G M_tot / r²) means V⁴ = a₀ G M_tot(r), so the total enclosed mass must converge. The Lean work is a clean ε-management of this, not a new idea.
  - This "Result" is the asymptotic baryonic Tully–Fisher relation, V⁴ = G M a₀. It is restated to talk about the dark part, using Md = M_tot − Mb.
- **Novelty.** This is known. V∞⁴ = G M a₀, with flat curves fixed by the total enclosed mass, is Milgrom's 1983 prediction and the standard MOND baryonic Tully–Fisher law. "Any extra unseen mass must have finite total" follows immediately and is folklore: under MOND, any missing mass enters only through M_tot in V∞⁴ = G M_tot a₀. Search: "MOND asymptotic flat rotation velocity V^4 = G M a0 total mass finite dark halo baryonic Tully-Fisher Milgrom 1983". Sources:
  - [astro-ph/9801102](https://arxiv.org/pdf/astro-ph/9801102)
  - [0801.3133 (The MOND paradigm)](https://arxiv.org/pdf/0801.3133)
  - [1405.1695 (MOND – a review)](https://arxiv.org/pdf/1405.1695)
  - [1112.3960 (Famaey & McGaugh)](https://arxiv.org/pdf/1112.3960)
  - [0806.2585](https://arxiv.org/pdf/0806.2585)
  - [1610.06909](https://arxiv.org/pdf/1610.06909)
- **Verdict.** It's a correct, properly hypothesis-dependent formalisation of a textbook MOND consequence (BTFR, which implies a finite total mass). It's worth keeping as a sanity-check theorem, but it is not a new result.
