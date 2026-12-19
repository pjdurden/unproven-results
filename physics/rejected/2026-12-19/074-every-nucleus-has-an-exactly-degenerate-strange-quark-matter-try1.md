# Every nucleus has an exactly degenerate strange quark matter partner

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [074-every-nucleus-has-an-exactly-degenerate-strange-quark-matter-try1.lean](074-every-nucleus-has-an-exactly-degenerate-strange-quark-matter-try1.lean)

## Result
Take any bound nucleus (Z, A), including ⁵⁶Fe. Then some electrically neutral composition of bulk quark matter contains a strictly positive amount of strange quarks and has exactly the same energy per baryon as that nucleus. So for every nucleus there is a neutral strange quark matter phase that is degenerate with it. That phase sits exactly at the stability boundary where turning the nucleus into strange matter stops costing energy and starts releasing it.

## How it follows from the hypothesis
1. Neutral compositions form a convex set. If two compositions are neutral, so is every mixture `(1-t)·a + t·b` with `0 ≤ t ≤ 1` (lemma `neutral_mix`).
2. Take the hypothesised ground state `g`. Its strangeness is strictly positive. If `g₃ = 0`, then `ud_unstable` would put it above iron, which contradicts the hypothesis that it lies below iron.
3. Fix a bound nucleus (Z, A). Its own flavour content `a` (with `ys = 0`) is neutral, by `atom_neutral`. Follow the straight segment from `a` to `g`. Along it the energy per baryon `seg(t)` is continuous in `t`, because `quarkE` is continuous (lemma `seg_cont`).
4. At `t = 0` the energy lies strictly above `nucE Z A`, by `atom_stable`. At `t = 1` it lies strictly below, because the ground state is below iron and iron is the lowest nucleus (`fe_min`).
5. By the intermediate value theorem there is some `t ∈ [0,1]` where `seg(t) = nucE Z A`. Since `seg(0)` is strictly larger, `t > 0`.
6. By step 1 the composition at `t` is neutral. Its strangeness is `t·g₃ > 0`, from steps 2 and 5.

## Why the hypothesis is needed
Consider the world where quark matter costs 940 MeV per baryon at every composition and every nucleus costs 930 MeV. It satisfies every background assumption. But no quark composition has energy equal to any nucleus, so the Result fails. Without the hypothesis nothing forces the quark energy surface to drop down to nuclear energies. The hypothesis supplies a point below every nucleus, and continuity then forces the crossing.

```lean
/-- Energy per baryon along the straight segment between two compositions. -/
def seg (w : World) (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) (t : ℝ) : ℝ :=
  w.quarkE ((1 - t) * a1 + t * b1) ((1 - t) * a2 + t * b2)
    ((1 - t) * a3 + t * b3) ((1 - t) * a4 + t * b4)

/-- Every bound nucleus is exactly degenerate with some neutral quark matter composition
containing strange quarks. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The headline claim and the first sentences of the English do match `Result`: for every bound (Z, A) there is a neutral composition with ys > 0 and `quarkE = nucE Z A`. The last sentence goes further. It says this phase "sits exactly at the stability boundary where turning the nucleus into strange matter stops costing energy and starts releasing it." `Result` says nothing about a boundary, a direction of crossing, uniqueness, or any conversion process. The level set can have many points, both along the segment and off it, and none of them is special. "Partner" also suggests a physical pairing that `Result` does not contain. Since that sentence claims more than `Result` says, the answer is NO.
- **FROM_WILD.** `Result` is the intermediate value theorem applied to the continuous `quarkE` on a straight path in a convex set. The path runs from a point strictly above `nucE` (`atom_stable`) to a point strictly below it. The hypothesis is used only to supply a neutral point with energy below ⁵⁶Fe. Its distinctive content goes unused: the claim that this point is the global minimum, the equilibrium ground state, is thrown away. Positive strangeness comes from the modelling premise `ud_unstable`, not from anything new in the hypothesis. So `Result` follows from much weaker input ("some neutral composition lies below iron") plus continuity, and it is a weakening of what `metastable` already gives.
- **Physical value.** The degenerate compositions are arbitrary off-equilibrium mixtures on a chosen line. They carry no physical meaning: they are not β-equilibrium matter, they are not the result of any process, and nothing could observe them. A level set of a continuous function says nothing about strangelets, strange stars, or metastability.
- **Search.** One query on strange-matter energy per baryon, degeneracy with nuclei, continuity and flavour found the standard background and no statement of this "degenerate partner" result. No paper states it, most likely because it is a trivial IVT consequence with no physical content, not because it is a new insight. Sources: [Weber, astro-ph/0407155](https://arxiv.org/pdf/astro-ph/0407155); [Weber et al., 0809.4228](https://arxiv.org/pdf/0809.4228); [Holdom, Ren & Zhang, 1707.06610](https://arxiv.org/abs/1707.06610v2); [Sedrakian, 1001.3294](https://arxiv.org/pdf/1001.3294); [hep-ph/9810529](https://arxiv.org/pdf/hep-ph/9810529).
- **Verdict.** Not worth keeping.
