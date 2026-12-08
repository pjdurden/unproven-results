# If every proton eventually decays, there is a stable positively charged particle lighter than the proton

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [067-if-every-proton-eventually-decays-there-is-a-stable-positive-try3.lean](067-if-every-proton-eventually-decays-there-is-a-stable-positive-try3.lean)

## Result
In any World where the proton's survival probability goes to 0, there is a species x such that:
- x has positive electric charge,
- x is strictly lighter than the proton, and
- x never decays: its survival probability is 1 at every time t.

Put simply, if protons do not last forever, their charge cannot just disappear. Charge conservation and kinematics force a lighter positive carrier to exist, and that carrier must be stable.

## How it follows from the hypothesis
1. **The proton's total width is positive.** Suppose the width W is at most 0. Then for t ≥ 0 the exponent −Wt is nonnegative, so survival(t) = exp(−Wt) ≥ 1 for all large t. That contradicts survival → 0. This step uses only the "every proton eventually decays" part of the hypothesis.
2. **Some proton channel F is open.** The width is a finite sum of rates. If every rate were at most 0, the sum would be at most 0, which contradicts step 1.
3. **Any decay of a positively charged parent produces a lighter positively charged particle.** Charge conservation makes the products' charges add up to the parent's charge, which is greater than 0. Charges are integers, so at least one product j has positive charge. Masses are nonnegative, so mass j is at most the products' total mass, which kinematics keeps strictly below the parent's mass.
4. Apply step 3 to the proton and F. This gives a positively charged species lighter than the proton, so the set S of such species is a nonempty finite set.
5. **Pick the lightest member x of S.** Suppose some rate of x were positive. Step 3 would give a positively charged product lighter than x, and so also in S. That contradicts x being lightest. So every rate of x is 0, its width is 0, and its survival is exp(0) = 1 at all times.

## Why the hypothesis is needed
Take a world whose only species is the proton, with no decay channels. All the modelling rules hold. But no species is lighter than the proton, so the Result fails. Without proton decay, nothing forces a lighter charged particle to exist.

The survival conjunct ("every proton eventually decays") does all the work here, through steps 1 and 2. The baryon-violation conjunct is not used.

```lean
/-- Some positively charged species, strictly lighter than the proton, never decays. -/
def Result (w : World) : Prop :=
  ∃ x : Fin w.n, 0 < w.charge x ∧ w.mass x < w.mass w.proton ∧
    ∀ t : ℝ, survival w x t = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim ("if every proton eventually decays, there is a stable positively charged particle lighter than the proton") says the same thing as Result: some x has charge > 0, mass(x) < mass(proton), and survival = 1 for all t. One small detail: Result requires survival = 1 for every real t, including negative t. That is fine, because the width is 0, so survival is exp(0) at every t.
- **Not from the wild part.** The wild part of the hypothesis is baryon-number violation, and the proof never uses that conjunct, as the writeup itself admits. The only thing it uses is "the proton has positive width," meaning the proton is unstable in any way at all. Everything else comes from assumptions built into the World structure: charge conservation, the kinematic condition that products are lighter than the parent, nonnegative masses and finitely many species. A minimal-element argument does the rest. In fact the argument shows something stronger: any unstable positively charged species forces a stable, lighter, positive species to exist. The proton is just one example of that, so its special role is decorative. The hypothesis also fails a hostile test: replace "protons decay through baryon violation" with "some charged particle decays" and the same Result follows. This is an exercise in finite combinatorics, not a consequence of grand unified theories.
- **Known physics.** The lightest charged particle has to be stable because charge is conserved. This is the textbook reason the electron is stable, and the positron is the conjugate case. The standard picture of proton decay, p → e⁺π⁰, already ends in a stable positron. The Lean statement just recasts that argument as a formal exercise. Search used: "electron stable lightest charged particle charge conservation proton decay positron". Sources:
  - [Physics Today – How long does an electron live](https://physicstoday.aip.org/news/how-long-does-an-electron-live)
  - [Big Think – Will protons last forever](https://bigthink.com/hard-science/will-protons-last-forever-why-scientists-are-searching-for-signs-of-decay/)
  - [Strassler on proton stability and baryon number](https://profmattstrassler.com/?p=1333)
  - [Electron Decay, hep-th/0312325](https://arxiv.org/pdf/hep-th/0312325)
- **Verdict: not worth keeping.** The baryon-violation conjunct does nothing, and the result is the standard stability argument for the lightest charged particle.
