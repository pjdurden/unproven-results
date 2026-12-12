# MOND dynamics leaves room only for dark halos of finite total mass

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [078-mond-dynamics-leaves-room-only-for-dark-halos-of-finite-tota-try2.lean](078-mond-dynamics-leaves-room-only-for-dark-halos-of-finite-tota-try2.lean)

## Result
In every galaxy, the enclosed dark mass `Md i r` converges to a finite limit as `r → ∞`. No galaxy can carry a dark halo whose mass keeps growing with radius.

Under Newtonian dynamics the reverse holds. A flat rotation curve needs an isothermal-type halo with `M_enc ∝ r`, so the dark mass grows without bound. Under the hypothesis this cannot happen in any galaxy.

The proof never uses the "little dark matter" clause `Md ≤ Mb/10`. The finiteness comes from the dynamical law alone, specifically from `law x ≥ x` and the deep-MOND limit. The clauses about the `a₀` window and `law x / x → 1` are not used either. The cap would only make `Md` bounded, and a bounded function need not converge. Convergence comes from the deep-MOND inversion.

## How it follows from the hypothesis
1. **Centripetal acceleration dies off.** By `flat`, `v → V`, so `v²/r → V²·0 = 0`. This step is `acc_tendsto`.
2. **The Newtonian field is squeezed to zero.** Let `g_N(r) = G(Mb+Md)/r²`. For `r > 0`, `orbit` gives `v²/r = law(g_N)`. Since `law x ≥ x` for `x > 0` and `law 0 = 0`, we get `0 ≤ g_N ≤ v²/r`. So `g_N → 0`. These are `gN_nonneg`, `gN_le` and the squeeze in `gN_tendsto`.
3. **The limit is approached from above.** `Mb → M > 0`, so eventually `Mb > 0` and `g_N > 0`. That means `g_N → 0⁺`, which is the filter `nhdsWithin 0 (Ioi 0)`.
4. **Apply the deep-MOND limit.** Composing the hypothesis limit with step 3 gives `q(r) := law(g_N)/√(a₀ g_N) → 1`. Then `v²/q → V²/1 = V²`.
5. **Invert the law exactly.** For `r > 0` with `v > 0` we have `v²/q = v²/((v²/r)/√(a₀g_N)) = r√(a₀ g_N)`, and `r√(a₀ G M_enc/r²) = √(a₀ G M_enc)`. So `√(a₀ G M_enc(r)) → V²`. These are `alg`, `sqrt_scale` and `heq`.
6. **Total enclosed mass converges.** Squaring gives `a₀ G M_enc → V⁴`. Multiplying by `(a₀G)⁻¹` gives `M_enc → V⁴/(a₀G)`, which is finite.
7. **Dark mass converges.** `Md = M_enc − Mb → V⁴/(a₀G) − M`.

## Why the hypothesis is needed
The Newtonian world `wNewt` (`law = id`) satisfies every modelling and observational axiom. It has finite baryonic mass and flat rotation curves. But its flat curves come from a dark halo `Md(r) = max r 0`, which grows without bound, so `Result` fails there.

The two clauses that do the work in steps 2 to 5 are "never weaker than Newton" and the deep-MOND limit `law x ~ √(a₀x)`. Together they turn the flatness of the curve into a finite total mass, `V⁴/(a₀G)`. A Newtonian law has `law(x)/√(a₀x) = √(x/a₀) → 0` instead, so the inversion in step 5 breaks down and an unbounded halo is allowed.

```lean
/-- Finite dark halos: in every galaxy the enclosed dark mass `Md i r` converges
to a finite limit as `r → ∞`. No galaxy carries a dark halo whose mass keeps
growing with radius. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The Result says that for every galaxy, `Md i r` converges to some finite D. The English headline ("only dark halos of finite total mass", "no halo whose mass keeps growing") says the same thing. The sentences about Newtonian isothermal halos are context and are not formalised in Result, but they don't overstate it. One small caveat: Result allows D < 0 in general, but here `Md_nonneg` rules that out. So MATCH holds.

**From the wild part: NO, for two reasons.**
- **The physical claim is already in the hypothesis.** Its "little dark matter" clause says `Md ≤ Mb/10`, and `flat` makes `Mb → M`. Together these already make `Md` bounded, so "no galaxy carries a growing halo" is assumed outright. The only thing Result adds is the step from bounded to convergent. That is a mathematical technicality, not new physics.
- **The convergence that is left is the asymptotic baryonic Tully–Fisher relation.** That relation is the deep-MOND clause `law x ~ √(a₀x)` evaluated on a flat rotation curve. The proof's steps 4 to 7 just invert `V² = √(a₀ G M_enc)` to get `M_enc → V⁴/(a₀G)`. Milgrom 1983 chose the deep-MOND form precisely so that V⁴ = G M a₀ would hold; in the literature it is called "built into" MOND rather than predicted by it. So Result is a restatement, or special case, of the hypothesis's own defining limit, reread as "dark mass converges." `wNewt` failing Result only shows that the deep-MOND clause matters. It does not show any non-trivial consequence.
- **Hostile reading.** Under MOND plus finite baryons, a model-builder could set `Md` to anything convergent and the hypothesis would still hold, so the conclusion carries no new constraint. It also says nothing about the contested evidence (wide binaries, clusters, cosmology).

**Novelty: KNOWN.** That deep-MOND asymptotics give a flat curve with V⁴ = G M_total a₀, so the dynamical mass is finite and fixed by V, is textbook MOND. It goes back to Milgrom 1983 and is covered in every review. Search used: "MOND asymptotic flat rotation curve V^4 = G M a0 baryonic Tully-Fisher Milgrom 1983 derivation". Sources:
- [Milgrom 1983, ApJ 270, 365](https://articles.adsabs.harvard.edu/pdf/1983ApJ...270..365M)
- [MOND – a review (arXiv:1405.1695)](https://arxiv.org/pdf/1405.1695)
- [Sanders & McGaugh, MOND as an alternative to dark matter (astro-ph/0204521)](https://arxiv.org/pdf/astro-ph/0204521)
- [astro-ph/9801102](https://arxiv.org/pdf/astro-ph/9801102)
- [Wikipedia: Modified Newtonian dynamics](https://en.wikipedia.org/wiki/Modified_Newtonian_dynamics)

**Verdict:** not worth keeping. It is the baryonic Tully–Fisher relation restated, and its physical content was already assumed by the dark-matter clause.
