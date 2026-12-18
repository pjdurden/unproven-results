# Strangeness threshold for quark matter bound below iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [074-strangeness-threshold-for-quark-matter-bound-below-iron-try3.lean](074-strangeness-threshold-for-quark-matter-bound-below-iron-try3.lean)

## Result
Assume strange quark matter is the true ground state. Then there is a single threshold strangeness s* > 0 per baryon with three properties:

1. **Below the threshold, everything is above iron.** Every neutral bulk quark-matter composition with fewer than s* strange quarks per baryon has a higher energy per baryon than ⁵⁶Fe.
2. **At the threshold, something ties with iron.** Some neutral composition with exactly s* strange quarks per baryon has exactly the same energy per baryon as ⁵⁶Fe.
3. **The ground state is strictly past the threshold.** Every ground-state composition of neutral quark matter has strictly more than s* strange quarks per baryon.

Physically: matter that turns into quark matter has to cross a fixed, nonzero strangeness level before it can be bound more tightly than iron. The threshold is sharp, because a composition degenerate with iron sits exactly on it. The true ground state is not on this edge. It lies strictly inside the bound region, so it can lose a finite amount of strangeness and still be more bound than iron.

## How it follows from the hypothesis
1. **The "bound below iron" set is compact.** Let K be the set of neutral compositions with energy at or below ⁵⁶Fe. K is closed because neutrality is a set of linear constraints and the energy is continuous. K is bounded because every coordinate lies in [0,3]. So K is compact (`KFe_closed`, `KFe_compact`).
2. **K is not empty, so a lowest-strangeness point exists.** The hypothesis gives a ground state lying strictly below iron, and that state is in K. Strangeness is continuous, so it has a minimiser p* on K. Set s* = ys(p*).
3. **s* > 0.** If s* were 0, then p* would be neutral two-flavour matter. The background premise puts such matter above iron, which contradicts p* being in K.
4. **Property 1.** A neutral composition with ys < s* cannot be in K, because s* is the minimum strangeness on K. So its energy is above iron.
5. **Lowering strangeness slightly (`push_down`).** Take any neutral composition with ys > 0 and energy below some level E. Mix it with a small fraction t of the neutral ud composition (1, 2, 0, 0). The mixture is still neutral, because the constraints are linear. Its strangeness is (1−t)·ys, which is lower. Since the energy is continuous, for small enough t the energy stays below E.
6. **Property 2.** Suppose p* were strictly below iron. Step 5 would then give a neutral composition below iron with strangeness less than s*, which contradicts step 4. So p* has exactly iron's energy.
7. **Property 3.** Any ground state has energy at most that of the hypothesis's ground state, which is strictly below iron. Step 4 then gives it strangeness at least s*. If its strangeness were exactly s*, step 5 applied to it would give a composition below iron with strangeness less than s*, which contradicts step 4 again. So its strangeness is strictly greater than s*.

## Why the hypothesis is needed
The `needs` world sets every quark-matter energy to 940 MeV and every nucleus to 930 MeV. This world satisfies all the background axioms (iron is minimal, ud matter is unstable, atoms are stable). Yet no quark-matter composition is degenerate with iron, so property 2 fails.

Every step of the argument depends on having at least one neutral composition at or below iron. Only the wild claim supplies one: the axioms by themselves say nothing about neutral matter that contains strangeness. The tie with iron (property 2) and the strict gap between the threshold and the ground state (property 3) both come from setting the strict inequality in the hypothesis against the continuity argument in step 5.

```lean
/-- Sharp strangeness threshold `s > 0` relative to ⁵⁶Fe: neutral quark matter with
strangeness below `s` lies above iron, some neutral composition with strangeness exactly `s`
is energy-degenerate with iron, and every ground-state composition has strangeness
strictly above `s`. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < s → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    (∃ yu yd ye, Neutral yu yd s ye ∧ w.quarkE yu yd s ye = w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye →
      (∀ a b c d, Neutral a b c d → w.quarkE yu yd ys ye ≤ w.quarkE a b c d) → s < ys)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The three numbered properties in the English match `Result` exactly. "A single threshold" is fine: properties 1 and 2 together force s to be unique. The "Physically:" paragraph goes a little further than `Result`. It says the ground state "can lose a finite amount of strangeness and still be more bound than iron" and that matter "has to cross" the threshold. `Result` states neither of these, and it contains no path or dynamics. Both are mild glosses, and the numbered claim itself is faithful.

**From the wild part.** This is a generic compactness and continuity argument (extreme value plus intermediate value) on a compact convex polytope. The setup is:
- f is a continuous function on that polytope.
- f > c on the face ys = 0.
- f < c at some point.

From that alone you get a minimum-ys point of the sublevel set {f ≤ c}, with f = c exactly there and every strict minimiser of f lying past it. The hypothesis is used only to supply one neutral composition strictly below iron, which is a weaker existence statement than "this is the ground state." The ground-state minimality only enters property 3, and only trivially: any global minimiser has energy at or below the witness, which is below iron.

None of this uses QCD or the physics of strange matter. `quarkE` is any continuous function, and `nucE` only matters through the single number E(⁵⁶Fe). The threshold s* depends on the energy over the whole composition polytope, including off β-equilibrium, so it is not a physical observable or a conversion path. Weak processes can move matter anywhere, so "has to cross" is not established by this. The result is a restatement of "some strange-matter composition is below iron, and two-flavour matter is not," dressed up as a theorem.

**Novelty.** The fact that E/A drops below about 930 MeV only once the strangeness fraction is large enough is standard in Farhi–Jaffe (1984) and later reviews, which plot E/A against strangeness fraction and parameter windows. The abstract threshold is the mathematical shadow of those curves. I found no paper stating this exact formal lemma, but its content is textbook. The search I ran was "strange quark matter critical strangeness fraction stability energy per baryon below iron Farhi Jaffe".

Sources:
- [Physics and Astrophysics of Strange Quark Matter (astro-ph/9809032)](https://arxiv.org/pdf/astro-ph/9809032)
- [Strangeness and Quark Matter review (hep-ph/9412316)](https://ar5iv.arxiv.org/html/hep-ph/9412316)
- [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Fermilab Conf-91-349-A](https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf)
- [Fermilab Pub-88-058-A](https://lss.fnal.gov/archive/1988/pub/Pub-88-058-A.pdf)
- [Strangelets: finite size and colour singletness (arXiv:1904.04534)](https://arxiv.org/pdf/1904.04534)

Verdict: not worth keeping.
