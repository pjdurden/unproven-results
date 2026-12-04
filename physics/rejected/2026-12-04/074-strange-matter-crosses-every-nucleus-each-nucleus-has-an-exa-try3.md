# Strange matter crosses every nucleus: each nucleus has an exactly degenerate strange composition

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [074-strange-matter-crosses-every-nucleus-each-nucleus-has-an-exa-try3.lean](074-strange-matter-crosses-every-nucleus-each-nucleus-has-an-exa-try3.lean)

## Result
If the Bodmer–Witten hypothesis holds, there is one fixed neutral quark-matter composition q that has the following property for every bound nucleus (Z, A). Mix q in a straight line with the nucleus's own flavour content (u, d, e per baryon, no strangeness). Some strictly intermediate mixture, with weight t in (0, 1), is:
- a valid electrically neutral bulk quark-matter composition,
- carries a strictly positive number of strange quarks per baryon, and
- has an energy per baryon exactly equal to that of the nucleus.

So every nucleus in the periodic table is energy-degenerate with some strange quark matter. All of these degenerate compositions lie on mixing lines that leave from the same composition.

## How it follows from the hypothesis
1. The existing theorem `metastable` uses the hypothesis to give a neutral composition q = (yu, yd, ys, ye) with ys > 0. Its energy is strictly below every bound nucleus, and every atom's strangeness-free composition is strictly above that nucleus.
2. Mixing preserves neutrality (`neutral_mix`). The neutral compositions form a convex set, because the constraints are linear equalities plus nonnegativity. So t·(atom) + (1−t)·q is neutral for every t in [0, 1].
3. Along this segment, the energy f(t) = quarkE(mix t) is continuous in t because `quarkE` is jointly continuous.
4. At t = 0, f(0) = E(q) is less than nucE Z A. At t = 1, f(1) is the energy of the atom's own deconfined flavour content, which is greater than nucE Z A (`atom_stable`).
5. By the intermediate value theorem, some t in [0, 1] has f(t) = nucE Z A. Both inequalities in step 4 are strict, so t ≠ 0 and t ≠ 1.
6. The strangeness of the mixture is t·0 + (1−t)·ys. Since t < 1 and ys > 0, this is positive.

## Why the hypothesis is needed
Without the hypothesis, quark matter can sit above iron everywhere. In the world `w0`, every nucleus has 930 MeV and every quark composition has 940 MeV. All the World axioms hold, but no quark composition is degenerate with ⁵⁶Fe, so `Result` fails. The crossing needs a quark composition strictly below the nucleus. Background physics never supplies one: strangeness-free matter is above iron by `ud_unstable`, and the axioms say nothing about strange matter. Only the Bodmer–Witten claim provides it.

```lean
/-- A composition `(yu, yd, ys, ye)` packed as a point of ℝ⁴. -/
def NeutralP (p : ℝ × ℝ × ℝ × ℝ) : Prop := Neutral p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Energy per baryon of bulk quark matter at a packed composition. -/
def E (w : World) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Flavour content of the neutral atom `(Z, A)`. -/
def atomComp (Z A : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (((A:ℝ) + Z) / A, (2 * (A:ℝ) - Z) / A, 0, (Z:ℝ) / A)

/-- Straight-line mixture `t·p + (1-t)·q` of two compositions. -/
def mixC (t : ℝ) (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (t * p.1 + (1 - t) * q.1, t * p.2.1 + (1 - t) * q.2.1,
   t * p.2.2.1 + (1 - t) * q.2.2.1, t * p.2.2.2 + (1 - t) * q.2.2.2)

/-- One neutral composition `q` exists such that, for every bound nucleus, a strictly
intermediate mixture of the nucleus's flavour content with `q` is neutral, has positive
strangeness, and has exactly the nucleus's energy per baryon. -/
def Result (w : World) : Prop :=
  ∃ q : ℝ × ℝ × ℝ × ℝ, NeutralP q ∧
    ∀ Z A, w.bound Z A → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      NeutralP (mixC t (atomComp Z A) q) ∧
      0 < (mixC t (atomComp Z A) q).2.2.1 ∧
      E w (mixC t (atomComp Z A) q) = w.nucE Z A
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches `Result`. It names one fixed neutral q. For each bound (Z, A) it gives some t in (0, 1) where the mix t·atomComp + (1−t)·q is neutral, has ys > 0, and has E exactly equal to nucE Z A. The phrase "every nucleus in the periodic table" means `bound`, which is fine. I see no overclaim beyond `Result`.
- **From the wild part: it's a trivial use.** The result is just the intermediate value theorem (IVT) applied to modelling axioms. The hypothesis contributes one weak fact: some neutral composition sits below ⁵⁶Fe. The proof doesn't use the minimising ("ground state") part.
  - The point above the nucleus comes from the axiom `atom_stable`.
  - Continuity along the segment comes from the axiom `quarkE_cont`.
  - Convexity of `Neutral` is linear algebra.
  - ys > 0 at the crossing is just (1−t)·ys with ys > 0, which `metastable` already gives (via `ud_unstable`).
  - Any continuous function that lies below a level at one point and above it at another crosses that level. Nothing here is specific to strange matter, metastability, or Bodmer–Witten physics.
- **The physics is empty.** Being "energy-degenerate" with an arbitrary non-equilibrium point on a straight-line mixture says nothing physical. These compositions aren't β-equilibrated and aren't reachable states. Equal bulk energy per baryon at zero pressure also ignores surface, Coulomb and finite-size terms, so it has no consequence for any nucleus.
- **The counterexample is cosmetic.** The constant-940 world `w0` shows the hypothesis is formally needed. But that only confirms that "a point below Fe exists" is the input. That input is a restatement of the weakest part of the hypothesis, not a use of its wild content.
- **Not worth keeping.** It's a corollary of the IVT with a grand title.
- **Novelty.** One search for strange-matter energy per baryon "degenerate with nucleus" plus "mixing line" found only standard Bodmer–Witten stability-window material (e.g. [arXiv:astro-ph/0407155](https://arxiv.org/pdf/astro-ph/0407155), [arXiv:1612.00755](https://arxiv.org/pdf/1612.00755), [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1), [arXiv:2007.04494](https://arxiv.org/pdf/2007.04494), [arXiv:1104.3352](https://arxiv.org/pdf/1104.3352)). No paper states this mixing-line result, almost certainly because it is trivial rather than new.
