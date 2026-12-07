# Every stable nucleus is exactly matched in energy by a partly strange quark composition on its way to the ground state

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [074-every-stable-nucleus-is-exactly-matched-in-energy-by-a-partl-try3.lean](074-every-stable-nucleus-is-exactly-matched-in-energy-by-a-partl-try3.lean)

## Result
There is one fixed, electrically neutral quark composition S that contains strange quarks. Every bound nucleus (Z, A) has its own break-even mixture of its atom's flavour content and S. Mixtures here are taken in fixed proportions per baryon. For each nucleus there is a mixing fraction t with 0 < t < 1 where:

- the mixture is a neutral quark composition,
- it contains a strictly positive number of strange quarks per baryon, and
- its bulk energy per baryon equals that nucleus's energy per baryon exactly.

So every nucleus is exactly degenerate with a partly strange bulk phase. That phase lies strictly between the nucleus's own non-strange flavour content and the strange composition. Only a fraction t of the way towards S is needed to reach break-even.

## How it follows from the hypothesis
1. The Hypothesis gives a neutral composition S = (yu, yd, ys, ye) whose energy per baryon is strictly below that of ⁵⁶Fe.
2. S has ys > 0. If ys = 0, then `ud_unstable` would put S above iron, which contradicts step 1.
3. Take a bound nucleus (Z, A). From `bound_valid` and `atom_neutral`, its flavour content a is a neutral composition.
4. Neutral compositions form a convex set (`neutral_mix`). The mixture (1 - t)·a + t·S is neutral for every t in [0, 1], and its strange content is t·ys.
5. The function f(t) = quarkE((1 - t)·a + t·S) is continuous. It is `quarkE_cont` composed with an affine map.
6. At t = 0, `atom_stable` gives f(0) > nucE(Z, A). At t = 1, steps 1 and `fe_min` give f(1) < nucE(Fe) ≤ nucE(Z, A).
7. The intermediate value theorem (`intermediate_value_Icc'`) gives a t in [0, 1] with f(t) = nucE(Z, A). Step 6 rules out t = 0 and t = 1, so 0 < t < 1. The strange content t·ys is then positive by step 2.

## Why the hypothesis is needed
Without a neutral composition strictly below iron, the energy level of a nucleus need never be reached by any quark composition. Take the world where quark matter costs 940 MeV per baryon for every composition and every nucleus costs 930 MeV. All the background axioms hold there, but no composition is degenerate with ⁵⁶Fe, so Result fails (`needs`).

Result is also strictly weaker than the Hypothesis, so it is not a restatement. With quarkE = 940 - 5·ys and nucE = 930, Result holds because the composition at ys = 2 sits exactly at 930. The Hypothesis fails, because nothing lies strictly below iron.

```lean
/-- Per-baryon flavour mixing: fraction `1 - t` of composition `a`, fraction `t` of `b`. -/
def mix (t a b : ℝ) : ℝ := (1 - t) * a + t * b

def Result (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    ∀ Z A, w.bound Z A → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      Neutral (mix t (((A:ℝ) + Z) / A) yu) (mix t ((2 * (A:ℝ) - Z) / A) yd)
        (mix t 0 ys) (mix t ((Z:ℝ) / A) ye) ∧
      0 < mix t 0 ys ∧
      w.quarkE (mix t (((A:ℝ) + Z) / A) yu) (mix t ((2 * (A:ℝ) - Z) / A) yd)
        (mix t 0 ys) (mix t ((Z:ℝ) / A) ye) = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'd reject this.

1. **MATCH.** The body of the English text tracks Result closely. The headline does not. It says the matching composition lies "on its way to the ground state," but Result never says S is the ground state. S is just some neutral composition with ys > 0, and the minimality clause of the Hypothesis is thrown away. "Every stable nucleus" is also not the same as `bound`, though that is minor. Under the rule "if unsure, answer NO," this is a NO.

2. **FROM_WILD.** The Hypothesis is logically necessary, but only as one endpoint. The result is the intermediate value theorem applied to that endpoint:
   - Hypothesis gives f(1) < nucE(Fe).
   - `atom_stable` gives f(0) > nucE(Z,A).
   - `quarkE_cont` makes f continuous, and convexity of `Neutral` is trivial linear algebra.
   - The IVT then gives a t with f(t) = nucE(Z,A).
   - ys > 0 comes from the background premise `ud_unstable`, not from the wild claim.

   The only part of the wild hypothesis used is "some neutral composition lies strictly below iron." Taking (Z,A) = ⁵⁶Fe, Result already asserts a neutral strange composition at exactly nucE(Fe). That is just the Hypothesis weakened from < to =, then copied across nuclei using the modelling assumptions. The authors' own note says Result is strictly weaker, which supports this reading.

   Physically, an equal-energy point on a straight line between two flavour compositions says nothing about conversion, barriers, metastability or strangelets. Its existence also depends on assuming the bulk energy is continuous along that path, which a first-order phase transition would break. Every interesting implication of Bodmer–Witten is absent, and the hypothesis is used only in a trivial, corollary-like way.

3. **NOVELTY.** The setup itself is textbook: two-flavour matter above about 930 MeV, three-flavour matter below. Given that, the existence of an intermediate equal-energy composition is an immediate IVT observation. It isn't a new physics result, so I've marked it KNOWN. I found no paper stating this exact "degenerate mixture" lemma, but that is because it has no physical content, not because it is novel. Search: "strange quark matter intermediate strangeness composition degenerate with nucleus energy per baryon Bodmer-Witten." Relevant hits:
   - https://arxiv.org/pdf/1612.00755 (Conditions for the existence of stable strange quark matter)
   - https://arxiv.org/pdf/astro-ph/0407155 (Strange Quark Matter and Compact Stars)
   - https://arxiv.org/pdf/1210.1968v1
   - https://arxiv.org/pdf/1510.04362 (From strangelets to strange stars)
   - https://arxiv.org/pdf/0809.4228 (Quark matter in compact stars)
   - https://arxiv.org/pdf/2007.04494 (Density dependent quark mass model revisited)
   - https://arxiv.org/pdf/1104.3352 (Strange stars in the Field Correlator Method)

Verdict: not worth keeping.
