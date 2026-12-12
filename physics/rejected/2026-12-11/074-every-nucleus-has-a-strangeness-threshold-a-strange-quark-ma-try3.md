# Every nucleus has a strangeness threshold: a strange quark-matter composition with exactly its energy, which cannot be reached by a lower straight-line route

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [074-every-nucleus-has-a-strangeness-threshold-a-strange-quark-ma-try3.lean](074-every-nucleus-has-a-strangeness-threshold-a-strange-quark-ma-try3.lean)

## Result
Take any bound nucleus (Z, A). There is a neutral composition p of bulk quark matter with these properties:
1. p contains strange quarks (ys > 0).
2. p has exactly the energy per baryon of the nucleus: quarkE(p) = nucE(Z, A).
3. Draw the straight line in composition space from the atom's own flavour content (no strange quarks, ye = Z/A) to p. Every composition on that line before p lies strictly above the nucleus in energy.

So strangeness must be added up to a definite, nonzero amount before quark matter on this line is degenerate with the nucleus. Below that amount, conversion is forbidden on energy grounds. p is the threshold, and it differs from nucleus to nucleus.

## How it follows from the hypothesis
1. (`metastable`, already proved from Hypothesis) There is a neutral ground state g with ys > 0 whose energy is below every nucleus.
2. Let a be the atom's composition. Let h(t) be the energy at seg(a, g, t) = a + t(g − a). Every point with t in [0, 1] is neutral (`neutral_seg`), because the constraints are linear and the sign conditions survive convex combination. h is continuous because quarkE is continuous.
3. h(0) > nucE(Z, A) by `atom_stable`, and h(1) < nucE(Z, A) by step 1.
4. Let T be the set of t in [0, 1] with h(t) ≤ nucE(Z, A). T is closed in a compact interval, and it is nonempty because 1 is in it. So T has a least element t*. Since h(0) > nucE(Z, A), t* > 0.
5. Apply the intermediate value theorem on [0, t*]. It gives c ≤ t* with h(c) = nucE(Z, A). Then c is in T, so c = t*. Hence h(t*) = nucE(Z, A) exactly, and h(t) > nucE(Z, A) for every t < t* (`threshold`).
6. Set p = seg(a, g, t*). Its strangeness is t*·ys(g) > 0. The segment from a to p is the start of the segment from a to g, because seg(a, p, s) = seg(a, g, s·t*) (`seg_seg`). So every point on it before p lies above the nucleus.

## Why the hypothesis is needed
Without the Bodmer–Witten hypothesis, quark matter may lie above every nucleus. In `flatWorld`, quarkE ≡ 940 and nucE ≡ 930. All World axioms hold, but no composition is degenerate with ⁵⁶Fe, so Result fails. Step 3 is where the wild claim does the work. Only a composition strictly below iron forces the energy curve to come down to each nuclear level. The background premises alone (u,d matter above iron, atoms stable) leave it entirely above.

```lean
/-- A composition as a 4-tuple `(yu, yd, ys, ye)`. -/
def NeutralP (p : ℝ × ℝ × ℝ × ℝ) : Prop := Neutral p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Energy per baryon of bulk quark matter at a composition tuple. -/
def Q (w : World) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Flavour content of the neutral atom `(Z, A)`. -/
def atomC (Z A : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (((A:ℝ) + Z) / A, (2 * (A:ℝ) - Z) / A, 0, (Z:ℝ) / A)

/-- Straight segment in composition space from `x` (t = 0) to `y` (t = 1). -/
def seg (x y : ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x.1 + t * (y.1 - x.1), x.2.1 + t * (y.2.1 - x.2.1),
   x.2.2.1 + t * (y.2.2.1 - x.2.2.1), x.2.2.2 + t * (y.2.2.2 - x.2.2.2))

/-- Strangeness threshold: every nucleus is exactly degenerate with some neutral strange
quark-matter composition, and the straight path from the atom's own flavour content to that
composition stays strictly above the nucleus until its endpoint. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ p : ℝ × ℝ × ℝ × ℝ, NeutralP p ∧ 0 < p.2.2.1 ∧
    Q w p = w.nucE Z A ∧
    ∀ s : ℝ, 0 ≤ s → s < 1 → w.nucE Z A < Q w (seg (atomC Z A) p s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English claims more than Result proves. (a) "It differs from nucleus to nucleus": Result says nothing about different nuclei getting different p. In the `sat` world every nucleus has nucE = 930, so the threshold is the same for all of them. (b) "Below that amount, conversion is forbidden on energy grounds" and "p is the threshold": Result only covers one straight line from the atom's composition toward one chosen point. It does not exclude a curved path, a different line, or a different strange composition at lower strangeness that already sits at or below nucE. So there is no "definite" strangeness threshold, only one crossing point on a line picked by the proof. (c) The headline "cannot be reached by a lower straight-line route" suggests a minimum over routes, which Result doesn't state.
- **FROM_WILD:** Result is the intermediate value theorem applied to a continuous function that is above the nuclear level at t=0 (from `atom_stable`) and below it at t=1. The hypothesis only supplies one neutral composition below iron. Its minimality ("ground state") is never used, and positive strangeness comes from the `ud_unstable` premise. Without the hypothesis there is nothing to prove, and `flatWorld` shows only that. The new content is pure mathematics, a level crossing of a continuous function, so the wild part is used only as an existence witness. Physically, the "threshold" depends on the arbitrary straight-line path and on the modelling choice that `quarkE` is defined and continuous across the flavour simplex. It is not a physical conversion barrier: real conversion happens through weak steps at finite A, with surface and Coulomb terms, as in Farhi–Jaffe's A_min analysis. This is a decorated special case. Not worth keeping.
- **NOVELTY:** One search: "strange quark matter threshold strangeness fraction degenerate with nucleus Farhi Jaffe minimum baryon number strangelet stability". I found no published statement of this exact path-dependent degeneracy point. That is because it is a trivial IVT corollary, not new physics. The related physics that is known is the stability criterion (energy per baryon below about 930 MeV), Farhi–Jaffe's finite-size stability windows, and A_min ≈ 50–200.

Sources:
- [hep-ph/9412316 (review)](https://ar5iv.arxiv.org/html/hep-ph/9412316)
- [1904.04534 Strangelets: finite size](https://arxiv.org/pdf/1904.04534)
- [hep-ph/0604134 Stability of strange star crusts and strangelets](https://ar5iv.arxiv.org/html/hep-ph/0604134)
- [2511.19799 Strangelet searches](https://arxiv.org/pdf/2511.19799)
- [astro-ph/0612784 Strangelets in cosmic rays](https://ar5iv.labs.arxiv.org/html/astro-ph/0612784)
