# Strange matter stability survives every small error in the quark matter equation of state

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [074-strange-matter-stability-survives-every-small-error-in-the-q-try2.lean](074-strange-matter-stability-survives-every-small-error-in-the-q-try2.lean)

## Result

There is a margin δ > 0 with the following property. Take any equation of state f for bulk quark matter that differs from the true energy per baryon by less than δ at every neutral composition. Under f there is still a neutral composition with strange quarks whose energy per baryon is more than δ below every nucleus.

In short, the Bodmer–Witten conclusion is not a knife-edge. A finite margin protects it against modelling error. Any equation of state that is close enough, including one that is not continuous and has no minimum, still predicts self-bound strange matter with a binding gap below iron. The proof also shows the converse: this robust statement implies the Hypothesis. The two are therefore equivalent, and the margin is the content of the hypothesis.

## How it follows from the hypothesis

1. From `Hypothesis`, the theorem `metastable` gives a neutral composition p with ys > 0. Its energy is strictly below every nucleus, so it is below ⁵⁶Fe in particular.
2. Let δ = (E_Fe − E(p))/3. This is positive.
3. Let f be any function within δ of `quarkE` on neutral compositions. Then f(p) < E(p) + δ.
4. For any bound nucleus, `fe_min` gives E_Fe ≤ E(Z,A). So f(p) + δ < E(p) + 2δ < E_Fe ≤ E(Z,A).
5. Converse (`reverse`): the neutral compositions form a closed subset of the box [0,3]³×[0,2]. That box is compact, so the subset is compact. Apply Result with f = `quarkE`, which is within δ of itself, to get a neutral point below iron. `quarkE` is continuous, so it attains a minimum on this compact set, and that minimum lies below iron. That is exactly `Hypothesis`.

## Why the hypothesis is needed

In the world of `notAlways`, every neutral composition sits at 940 MeV, above iron at 930 MeV. If Result held there, step 5 would produce a global minimiser below iron and contradict `notAlways`. So in that world Result fails. The binding gap below every nucleus comes only from the claim that some strange quark matter lies below ⁵⁶Fe. The background premises (iron is the lowest nucleus, two-flavour matter is unbound, atoms are stable) never supply it.

```lean
/-- Robust Bodmer–Witten stability: there is a margin δ > 0 such that every equation of
state within δ of the true one (on neutral compositions) still has a neutral strange
composition bound by more than δ relative to every nucleus. -/
def Result (w : World) : Prop :=
  ∃ δ > 0, ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ a b c d, Neutral a b c d → |f a b c d - w.quarkE a b c d| < δ) →
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
      ∀ Z A, w.bound Z A → f yu yd ys ye + δ < w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English text claims more than `Result` says.
  - It says "the proof also shows the converse… the two are therefore equivalent." `Result` is one-directional. The `reverse` lemma it cites is not part of the stated Result, and it is not shown here.
  - "Not a knife-edge" and "a finite margin protects it against modelling error" read physical robustness into a purely formal fact. The δ is not tied to any physical scale or uncertainty. It is just a third of whatever the gap below iron happens to be, and it can be arbitrarily small.
  - The "Why the hypothesis is needed" section is an argument about one world. It is not part of the Result either.
- **FROM_WILD fails.** `Result` restates the Hypothesis with a margin and adds nothing new.
  - Any strict inequality E(p) < E_Fe gives a positive gap, and δ = gap/3 then survives perturbations smaller than δ in sup-norm. That is a fact about real numbers, not about physics.
  - `0 < ys` comes from the modelling axiom `ud_unstable` (two-flavour matter lies above iron), not from the wild claim.
  - "Below every nucleus" comes from the axiom `fe_min`.
  - The Hypothesis contributes only "some neutral point lies below iron". The authors concede the two statements are equivalent, so this is the restatement case, which counts as NO.
  - The minimiser clause of the Hypothesis is never used. The perturbed f is only evaluated at the one fixed point p, so "robust even for discontinuous f with no minimum" means nothing.
- **NOVELTY: KNOWN.** How sensitive the strange-matter stability window is to the equation of state, across bag constant, strange-quark mass, the QCD coupling αs and the colour-superconducting gap Δ, is standard literature. The ε/3 argument is also textbook. One search (standard mode):
  - [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1) shows the stability window depends strongly on model parameters and can nearly close.
  - [arXiv:1702.02081](https://arxiv.org/pdf/1702.02081) finds a stability window for each pairing gap Δ in CFL strange stars.
  - [MDPI Particles 9(2):53](https://www.mdpi.com/2571-712X/9/2/53) maps the absolute-stability window against the bag constant, αs and the strange-quark mass.
  - [arXiv:2405.18249](https://arxiv.org/html/2405.18249v1) finds excluded-volume corrections leave the window unchanged.
  - Also returned: [arXiv:1303.2196](https://arxiv.org/pdf/1303.2196), [arXiv:2402.08835](https://arxiv.org/pdf/2402.08835) and [arXiv:1210.2350](https://pdf.arxiv.org/pdf/1210.2350).
- **Verdict: not worth keeping.** It is a trivial margin version of the Hypothesis, its physical framing claims more than the maths shows, and the content is known.
