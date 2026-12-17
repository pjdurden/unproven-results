# A sharp critical strangeness at which bulk quark matter is degenerate with iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [074-a-sharp-critical-strangeness-at-which-bulk-quark-matter-is-d-try3.lean](074-a-sharp-critical-strangeness-at-which-bulk-quark-matter-is-d-try3.lean)

## Result
If the hypothesis holds, there is a critical strangeness per baryon `s*` with `0 < s* ≤ 2` that sets a sharp threshold:
1. Every neutral bulk quark composition with fewer than `s*` strange quarks per baryon lies strictly above ⁵⁶Fe.
2. Some neutral composition with exactly `s*` strange quarks per baryon has exactly the energy per baryon of ⁵⁶Fe.
3. Every neutral composition strictly below ⁵⁶Fe has strictly more than `s*` strange quarks per baryon.

So a hypothetical strange ground state does more than add a lower state somewhere. It forces a sharp boundary inside composition space. Below that boundary in strangeness, no quark matter competes with iron. At the boundary, the energy touches iron exactly. Above it lie all the states that beat iron.

## How it follows from the hypothesis
1. Let `K` be the set of neutral compositions `(yu, yd, ys, ye)` whose energy is at or below ⁵⁶Fe. `K` is closed because the neutrality conditions are closed and `quarkE` is continuous.
2. Every point of `K` has all coordinates in `[0, 3]`, so `K` is a closed subset of a compact box. That makes `K` compact.
3. The hypothesis gives a ground state below ⁵⁶Fe, so `K` is nonempty. The continuous function `ys` therefore reaches a minimum `s*` on `K` at some point `m`.
4. Descent lemma: let `q` be a neutral composition strictly below ⁵⁶Fe. Then `q` has `ys > 0`, because two-flavour matter lies above iron. Take the straight segment from `q` to the neutral two-flavour point `(1, 2, 0, 0)`. Every point on it is neutral, and its strangeness is `(1 - t) ys`. The energy is continuous along the segment, starts below iron and ends above iron. By the intermediate value theorem it equals the iron energy at some `t > 0`. That point lies in `K` and has strictly less strangeness than `q`.
5. Applying step 4 to any state below iron gives a point of `K` with smaller strangeness. Since `s*` is the minimum on `K`, every state strictly below iron has `ys > s*` (item 3).
6. If `m` were strictly below iron, step 5 would give `s* < s*`. So `m` has exactly the iron energy (item 2).
7. If `s* = 0`, then `m` would be neutral two-flavour matter at or below iron, which contradicts `ud_unstable`. So `s* > 0`. Neutrality gives `s* ≤ 2`.
8. If a neutral composition with `ys < s*` were at or below iron, it would lie in `K` with strangeness below the minimum. So it lies strictly above iron (item 1).

## Why the hypothesis is needed
Item 2 requires some neutral quark matter at or below iron, and that is exactly what the wild claim provides. Take a world that satisfies every background premise but where all quark matter sits at 940 MeV while every nucleus sits at 930 MeV. No composition is degenerate with iron, so `Result` fails there (theorem `needs`).

```lean
/-- Critical strangeness: there is `s*` in `(0, 2]` such that neutral bulk quark matter with
fewer than `s*` strange quarks per baryon lies strictly above ⁵⁶Fe, some neutral composition
with exactly `s*` is exactly degenerate with ⁵⁶Fe, and every neutral composition strictly below
⁵⁶Fe has strangeness strictly above `s*`. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s ≤ 2 ∧
    (∃ yu yd ye, Neutral yu yd s ye ∧ w.quarkE yu yd s ye = w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < s → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye < w.nucE 26 56 → s < ys)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. MATCH (YES, with a small caveat).** Items 1–3 of the English say the same thing as the three clauses of `Result`, including `0 < s* ≤ 2`. The summary is slightly too strong in one place. "Sets a sharp threshold" and "above it lie all the states that beat iron" could be read as saying every composition with `ys > s*` beats iron. `Result` does not say that. It only says that anything below iron has `ys > s*`. The numbered items are worded correctly, so I'm answering YES, but the framing should be toned down.

**2. FROM_WILD (NO).**
- **Most of the hypothesis is never used.** The proof uses only one thing from it: some neutral composition lies strictly below ⁵⁶Fe. That just makes the set K nonempty. The claim that this point is the global minimiser is never used, and neither is the "β-equilibrium ground state" reading.
- **The rest is general topology.** K is a sublevel set of a continuous function, cut down to a compact simplex. Minimise the coordinate `ys` over it. The intermediate value theorem along a straight line to `(1,2,0,0)` puts that minimiser exactly at the iron energy. Together with `ud_unstable`, this holds for any continuous function on that simplex that is positive on the `ys = 0` face and negative somewhere. No quark-matter physics goes in: no bag constant, no `m_s`, no Fermi-sea structure. So the "critical strangeness" is defined by the minimisation itself, not derived from physics.
- **The "needs" theorem is weak.** It only shows the result fails when nothing lies below iron. That shows the hypothesis is used for nonemptiness, not that it does real work.
- **s\* has no physical meaning.** The energy function is defined on arbitrary off-equilibrium mixtures of flavour and electrons. Bulk matter never sits at those points, because weak interactions relax it to β-equilibrium. The interpolation between the ground state and `(1,2,0,0)` also has no physical meaning, and the theorem pins down nothing measurable about s\*.

**3. NOVELTY (NOT FOUND, for the exact formal statement).** The physics behind it is standard. Farhi–Jaffe (1984) and later papers plot energy per baryon against strangeness fraction f_s. They locate the minimum near f_s ≈ 0.7 for m_s ≈ 150 MeV and compare the curve with iron or nucleon thresholds. Where that curve crosses 930 MeV is effectively the "critical strangeness" here. I found no paper stating this exact abstract degeneracy lemma, probably because it is a direct consequence of the intermediate value theorem. Search: "Farhi Jaffe strange matter energy per baryon as function of strangeness fraction minimum strangeness stable strangelet".

**Verdict:** not worth keeping. It is a generic topology lemma dressed in strange-matter language, and it uses the wild hypothesis only to make a set nonempty.

Sources:
- [Physics of Strange Matter (nucl-th/9801062)](https://arxiv.org/pdf/nucl-th/9801062)
- [Gilson & Jaffe, hep-ph/9302270](https://arxiv.org/pdf/hep-ph/9302270)
- [Stability of strange quark matter (hep-ph/0110091)](https://ar5iv.labs.arxiv.org/html/hep-ph/0110091)
- [The NJL model and strange quark matter (hep-ph/0210295)](https://arxiv.org/pdf/hep-ph/0210295)
- [Strangelets: finite size and colour singletness (1904.04534)](https://arxiv.org/pdf/1904.04534)
