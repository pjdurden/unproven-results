# Genuine third-order interference survives small contamination and measurement error

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-survives-small-contaminatio-try2.lean](010-genuine-third-order-interference-survives-small-contaminatio-try2.lean)

## Result

Suppose a multi-slit experiment shows genuine third-order interference. Then the experiment fixes a tolerance δ > 0 with the following property. Replace any fraction t < δ of the runs with any other process q whose detection rates lie in [0,1]. This process can be ordinary quantum light, classical noise or anything else. Then shift every recorded rate by an arbitrary error r with |r| < δ. The observed rates (1 − t)·prob + t·q + r still have a nonzero Sorkin term I₃ on some triple of disjoint slit sets.

So genuine third-order interference is an open, robust property of the statistics. In principle, a finite-precision experiment with imperfect sources could confirm it. A zero third-order term is different, because no finite-precision experiment can confirm it. This asymmetry is what three-slit experiments run into: they can bound I₃ but cannot show it is zero.

## How it follows from the hypothesis

1. **Rates are at most 1.** Every rate is nonnegative, and the rates for one configuration sum to at most 1. So 0 ≤ prob(S,o) ≤ 1 (`prob_le_one`).
2. **A uniform bound on I₃.** For any table of rates in [0,1], I₃ has four plus-signed terms and three minus-signed terms. So |I₃| ≤ 4 (`I3of_abs_le`). This bound applies both to the world and to the contaminating process.
3. **Errors add up at most sevenfold.** If every entry of an error table satisfies |r| < δ, then |I₃(r)| < 7δ (`I3of_abs_lt`).
4. **I₃ is linear.** I₃((1−t)p + tq + r) = (1−t)·I₃(p) + t·I₃(q) + I₃(r) (`I3of_contaminated`).
5. **Choose δ.** The hypothesis gives disjoint sets A, B, C and an outcome o with x := I₃(w; A,B,C,o) ≠ 0. Set δ = |x|/42, which is greater than 0.
6. **The term cannot cancel.** Suppose the contaminated term were zero. Then x = t·x − t·y − z, with |y| ≤ 4, |z| < 7δ, |t·x| ≤ 4t and t < δ. This gives |x| < 8δ + 7δ = 15|x|/42, which is impossible because x ≠ 0. The proof treats the signs of x separately.

## Why the hypothesis is needed

In the world `w0`, no particle is ever detected. Given any δ > 0, take t = 0 and q = r = 0. The observed rates are all zero, so every I₃ vanishes and Result fails (`needs`). The converse also holds (`reverse`): setting t = 0, q = prob and r = 0 recovers the hypothesis. So this robustness property belongs exactly to worlds with genuine third-order interference.

```lean
/-- Sorkin's third-order term for an arbitrary table of detection rates. -/
def I3of {n m : ℕ} (p : Finset (Fin n) → Fin m → ℝ) (A B C : Finset (Fin n)) (o : Fin m) : ℝ :=
  p (A ∪ B ∪ C) o - p (A ∪ B) o - p (B ∪ C) o - p (A ∪ C) o + p A o + p B o + p C o

/-- Rates seen when a fraction `t` of runs comes from another process `q` and every
rate is further shifted by a measurement error `r`. -/
def contaminated {n m : ℕ} (p q r : Finset (Fin n) → Fin m → ℝ) (t : ℝ) :
    Finset (Fin n) → Fin m → ℝ :=
  fun S o => (1 - t) * p S o + t * q S o + r S o

/-- Third-order interference is robust: some positive tolerance `δ` such that any
admixture (fraction below `δ`) of any process with rates in `[0,1]`, plus any
measurement error below `δ` on every rate, still leaves a nonzero third-order term. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (q r : Finset (Fin w.nPaths) → Fin w.nOut → ℝ) (t : ℝ),
      (∀ S o, 0 ≤ q S o ∧ q S o ≤ 1) → (∀ S o, |r S o| < δ) → 0 ≤ t → t < δ →
      ∃ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        Disjoint A B ∧ Disjoint B C ∧ Disjoint A C ∧
        I3of (contaminated w.prob q r t) A B C o ≠ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The main formal claim is translated correctly: some δ > 0 exists; any admixture fraction 0 ≤ t < δ of any process q with rates in [0,1]; any per-entry error |r| < δ; and the contaminated table still has I₃ ≠ 0 on some disjoint triple. The English goes further than Result in three places, so I answer NO:
- It says a zero third-order term "cannot be confirmed by any finite-precision experiment." Result says nothing about zero-I₃ worlds. That asymmetry is commentary and is not proved.
- It says "this robustness property belongs exactly to worlds with genuine third-order interference." That rests on the lemmas `needs` and `reverse`, which are not part of Result.
- It calls the contaminated tables "observed rates." They need not be valid rates: with r < 0 or t > 0 they can go negative or above 1, and they are not Worlds. This is a minor point, but it overstates the physical reading.

**From the wild part.** No. Result only says that where a continuous (here linear) function is nonzero, it stays nonzero under small perturbations. I₃ is a fixed ±1 combination of 7 table entries. With entries in [0,1], |I₃| ≤ 4, so with δ = |x|/42 the value cannot cancel. The hypothesis contributes nothing beyond "some x ≠ 0 exists." Nothing about the Born rule, quantum measure theory or post-quantum structure is used. Any functional F and any world with F ≠ 0 would give the same theorem. The write-up itself shows `reverse` (t = 0, q = prob, r = 0), so Result is logically equivalent to the Hypothesis: it is a restatement with an ε-neighbourhood attached. The modelling assumptions do only one job: `prob_le_one` bounds |t·I₃(p)|.

**Novelty.** I did not find this proved as a standalone theorem, but its content is already in the literature as the standard way of reading experiments:
- A nonzero Sorkin parameter beyond the error budget counts as evidence, and a null result only bounds |κ|. Sinha et al. 2010 and the later three-slit and atomic tests report κ consistent with zero within error.
- A microwave triple-slot experiment reported a nonzero value "much above the error bound" and blamed systematics (boundary effects). This is the real problem with the claimed "confirmation in principle": systematic deviations from the idealized model (non-classical paths, nonlinearity, changed boundary conditions) produce I₃ ≠ 0 within the Born rule. Result's bounded additive-noise model does not cover them, so the asymmetry does not settle the physics.
- The maths (preimage of ℝ∖{0} under a continuous map is open) is textbook.

**Verdict:** Not worth keeping. It is a trivial openness lemma presented as physics, and the English overclaims.

Search: "Sorkin parameter third-order interference systematic error nonzero robust detection finite precision three-slit."

Sources:
- [Sorkin 1994, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
- [Sinha et al., arXiv:1007.4193](https://arxiv.org/abs/1007.4193)
- [An atomic test of higher-order interference, arXiv:1911.12953](https://arxiv.org/pdf/1911.12953)
- [On the superposition principle in interference experiments, arXiv:1412.2198](https://arxiv.org/pdf/1412.2198)
- [BEC-based test of Born's rule, arXiv:2409.04163](https://arxiv.org/html/2409.04163v1)
- [arXiv:1610.09143](https://arxiv.org/pdf/1610.09143.pdf)
- [arXiv:2112.06965](https://www.arxiv.org/pdf/2112.06965)
- [PMC4431397](https://pmc.ncbi.nlm.nih.gov/articles/PMC4431397)
