# Baryon-number violation cannot be absorbed by mixing with electric charge or by reassigning heavier states

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [067-baryon-number-violation-cannot-be-absorbed-by-mixing-with-el-try2.lean](067-baryon-number-violation-cannot-be-absorbed-by-mixing-with-el-try2.lean)

## Result
Take any additive quantum number Q that every decay with nonzero rate conserves. Suppose that on the proton and on every species no heavier than the proton, Q equals baryon number plus a fixed rational multiple c of electric charge, Q = B + cQ_em. Then no such Q exists, for any value of c.

So once the proton decays through a channel that changes baryon number, no conserved replacement for baryon number can exist. You cannot build one by mixing in electric charge, and you cannot build one by giving heavier exotic states different quantum numbers. Light matter really does lose its conserved "matter number". This matters because B − L style rescues and charge mixing are exactly how one would try to keep some baryon-like quantity conserved.

## How it follows from the hypothesis
1. The hypothesis gives an open proton channel F, with rate(p, F) > 0, whose total baryon number is not 1.
2. Masses are nonnegative, so each product's mass is at most the total mass of the products. That total is below the proton mass (kinematics). So every product is lighter than the proton (lemma `le_sum_of_nonneg`, `mem_light`).
3. Because of step 2, Q equals B + cQ_em on every product. Summing over the channel gives ΣQ(F) = ΣB(F) + c·ΣQ_em(F) (lemma `sum_lin`).
4. Charge conservation makes ΣQ_em(F) equal to 1. Q also agrees with B + cQ_em on the proton itself, so Q(p) = 1 + c.
5. Q is conserved in this decay, so ΣB(F) + c = 1 + c. That gives ΣB(F) = 1 = B(p), which contradicts the baryon violation in step 1.

## Why the hypothesis is needed
Consider the example world with zero proton decay rate. No decay happens there, so Q = B (with c = 0) is conserved vacuously, and Result fails. The proof uses the baryon-violating clause of the hypothesis directly. Without it, ordinary baryon number itself would be a valid Q.

```lean
/-- An additive quantum number `Q` is conserved by every decay that actually occurs. -/
def Conserved (w : World) (Q : Fin w.n → ℚ) : Prop :=
  ∀ a F, 0 < w.rate a F → (F.map Q).sum = Q a

/-- No conserved additive quantum number equals baryon number plus a multiple of electric
charge on the proton and on all species no heavier than the proton. -/
def Result (w : World) : Prop :=
  ∀ c : ℚ, ¬ ∃ Q : Fin w.n → ℚ, Conserved w Q ∧
    ∀ a, w.mass a ≤ w.mass w.proton → Q a = w.baryon a + c * (w.charge a : ℚ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal content of the English matches Result: no conserved additive Q equals B + c·Q_em on the proton and on species no heavier than it, for any c. The commentary goes further than Result, though.
  - It says the result rules out "B − L style rescues". It does not. B − L is not of the form B + c·Q_em: neutrinos carry L but have zero charge, and the positron has L = −1. Real p → e⁺π⁰ conserves B − L, which is the standard GUT fact. Result only excludes one narrow family, B plus some charge, and says nothing about lepton number.
  - "Light matter really does lose its conserved 'matter number'" overclaims. The toy world simply contains no lepton-number field.
  - Under a hostile reading this is enough for NO.
- **FROM_WILD.** Result is close to a restatement of the second conjunct of the Hypothesis, "some open proton channel changes B". The proof is one line of linear algebra: if Q = B + cQ_em on the decay products and on p, and charge is conserved (a modelling assumption), then ΔQ = ΔB ≠ 0. The "lighter than the proton" step is plain bookkeeping that follows from `kinematic` and `mass_nonneg`. The wild part, that every proton eventually decays (survival → 0), is never used. Only an instantiated existence of one B-violating channel is needed, which is the definition of baryon-number violation. So the result follows from the hypothesis's definition plus assumptions, not from anything deep in it. The "why needed" example (zero rate makes B conserved) is trivial.
- **NOVELTY.** It is textbook that once B is violated in a charge-conserving decay, no B + c·Q_em can be conserved: the two quantities are linearly independent and only ΔB ≠ 0 enters. The physically meaningful question is which combination stays conserved. The literature answers that: B − L for dimension-6 GUT operators (p → e⁺π⁰ has ΔB = ΔL = 1). The Result is strictly weaker than that known statement. My search found nothing stating this exact B + c·Q_em form, but it is a trivial corollary of standard selection-rule reasoning.
- **Verdict:** not worth keeping.

Sources:
- [Grand Unification and B & L Conservation (hep-ph/9808465)](https://arxiv.org/pdf/hep-ph/9808465)
- [Proton decay review (2306.02401)](https://arxiv.org/pdf/2306.02401)
- [Syndetic Extension of Baryon and Lepton Numbers (1805.05056)](https://arxiv.org/pdf/1805.05056)
- [Advantages of Unity with SU(4)-Color (1706.09531)](https://arxiv.org/pdf/1706.09531)
