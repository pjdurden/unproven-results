# A single particle can reveal the parity of three hidden coin flips better than chance

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [010-a-single-particle-can-reveal-the-parity-of-three-hidden-coin-try1.lean](010-a-single-particle-can-reveal-the-parity-of-three-hidden-coin-try1.lean)

## Result

Take any world in which the hypothesis holds. Then there are three distinct individual slits i, j, k and a fixed set D of other slits held open, with the following property.

Three fair coins are flipped in secret. Each coin controls one shutter: slit i is open exactly when x = 1, slit j when y = 1, slit k when z = 1. One particle is sent. An observer sees only which pixel clicked, or that nothing clicked, and must guess whether the number of heads is odd or even.

**The observer has a deterministic guessing rule that succeeds with probability strictly greater than 1/2.**

This is surprising for three reasons:

- The parity of three fair bits is independent of any one or two of them, so the particle carries information about all three bits jointly.
- The bits control three single slits, although the hypothesis only speaks of three possibly large groups of slits.
- The failure to detect a particle is counted as an honest record, so the advantage does not come from discarding runs.

The converse is also proved. If Sorkin's third-order term vanishes on all disjoint path sets, as it does under the squared-amplitude rule, every such game is won with probability exactly 1/2. The parity game is therefore an exact operational test for third-order interference.

## How it follows from the hypothesis

1. **Telescoping (`telescope`).** If a function of finite sets differs between A and the empty set, then adding the elements of A one at a time must change its value at some step. This yields one element a and a partial set X inside A, with a not in X.
2. **Localisation (`telescope3`).** The hypothesis gives disjoint groups A, B, C with nonzero third-order term. Since nothing arrives when all slits are closed, this term is a full three-fold difference. Applying step 1 to A, then B, then C gives single slits a, b, c and a background D = X ∪ Y ∪ Z whose three-fold difference is nonzero at some pixel.
3. **Distinctness.** Disjointness of A, B, C makes a, b, c distinct and keeps them outside D.
4. **Parity is the three-fold difference (`setting_eq`, `pick`, `score_eq`).** For each record r, add its probabilities over the four odd shutter settings, and separately over the four even settings. At a pixel, odd weight minus even weight is exactly the three-fold difference. The success probability of a guessing rule is 1/8 of the sum over records of the weight it selects.
5. **Normalisation (`odd_total`, `even_total`).** Including the "no click" record, the odd weights sum to 4 and so do the even weights.
6. **Optimal guess (`best_guess`, `advantage`).** Guess the parity with the larger weight. Each record then contributes at least the average of its two weights, and strictly more at the pixel from step 2. The total exceeds 4, so the success probability exceeds 4/8 = 1/2.
7. **Converse (`reverse`).** The three-fold difference for i, j, k over D equals I3(D ∪ {i}, {j}, {k}) − I3(D, {j}, {k}). If all third-order terms vanish, odd and even weights agree at every pixel. By step 5 they also agree for "no click", so every guess wins with probability exactly 1/2.

## Why the hypothesis is needed

By the converse, any world without third-order interference violates the Result, because every guessing rule in every such game scores exactly 1/2. The frozen file already contains a world without the hypothesis, the one where no particle is ever detected, and this proves `needs`. The advantage is thus equivalent to the wild claim and does not follow from the general probability rules in `World`.

```lean
/-- The set of open slits when the slits in `D` are always open and the three
shutters `i`, `j`, `k` are opened according to the bits `x`, `y`, `z`. -/
def setting {n : ℕ} (D : Finset (Fin n)) (i j k : Fin n) (x y z : Bool) :
    Finset (Fin n) :=
  D ∪ (bif x then {i} else ∅) ∪ (bif y then {j} else ∅) ∪ (bif z then {k} else ∅)

/-- Probability of each possible record of a one-particle run: either a click at
pixel `o`, or no click at all. -/
def readout (w : World) (S : Finset (Fin w.nPaths)) : Option (Fin w.nOut) → ℝ
  | some o => w.prob S o
  | none => 1 - ∑ o, w.prob S o

/-- Three fair coins `x`, `y`, `z` set the shutters, one particle is sent, and the
observer applies the rule `g` to the record in order to guess the parity of the
three coins. This is the probability that the guess is right. -/
def parityScore (w : World) (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths)
    (g : Option (Fin w.nOut) → Bool) : ℝ :=
  (1 / 8) * ∑ r : Option (Fin w.nOut), ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
    if g r = Bool.xor (Bool.xor x y) z then readout w (setting D i j k x y z) r else 0

/-- For some three distinct single slits and some fixed background of other open
slits, one particle lets an observer guess the parity of three hidden fair bits
with probability strictly better than one half. -/
def Result (w : World) : Prop :=
  ∃ (D : Finset (Fin w.nPaths)) (i j k : Fin w.nPaths),
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ i ∉ D ∧ j ∉ D ∧ k ∉ D ∧
      ∃ g : Option (Fin w.nOut) → Bool, 1 / 2 < parityScore w D i j k g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH.**
- The bolded claim is what `Result` says: distinct single slits i, j, k, a background D that excludes them, shutters set by three fair bits, "no click" counted as a record, and a deterministic rule g with score strictly above 1/2.
- The title drops the condition "in a world with third-order interference". The body restores it.
- The converse and the "exact operational test" remark are not part of `Result`. The text presents them as separately proved (`reverse`), and I did not see that Lean statement. The converse is mathematically correct.
- "Reveal" oversells the result, because the advantage can be arbitrarily small.

**FROM_WILD.**
- The result does not follow from the `World` axioms alone. The never-click world `w0` violates it, and so does any world with zero third-order term. The hypothesis is therefore really used.
- It fails on the "restatement" criterion. For a fixed D, i, j, k, let Δ_r be the odd-setting weight minus the even-setting weight for record r. The best score is exactly 1/2 + (1/16) Σ_r |Δ_r|.
- At a pixel, Δ_r is Sorkin's three-fold alternating sum over a background: I3(D∪{i},{j},{k}) − I3(D,{j},{k}). So "parity score > 1/2" just says "some third-order difference is nonzero", written as a guessing probability.
- The parity of the three shutter bits is the sign pattern in the definition of I3. The game is that definition read aloud, plus the standard optimal two-way guess.
- The only extra content is the reduction from groups of slits to single slits with a background. That is elementary telescoping of a set function, with no new physics.
- The submission itself says the advantage is "equivalent to the wild claim". No independent consequence is derived, such as a new effect, a conflict with another principle, or a quantitative bound.

**NOVELTY.** The core idea is published.
- S. Horvat and B. Dakić, "Interference as an information-theoretic game", Quantum 5, 404 (2021): https://quantum-journal.org/papers/q-2021-03-08-404/ ; https://arxiv.org/abs/2003.12114 ; HTML version read: https://ar5iv.labs.arxiv.org/html/2003.12114
    - The abstract says the order of interference is "in one-to-one correspondence with the parity order of these games".
    - In their game, slits are secretly open or blocked according to bits, Alice sends a particle, and Bob must output the parity.
    - For binary inputs, they define the order-m interference term as the average winning probability minus 1/2. For a single quantum system it vanishes for m > 2. The m = 3 case is this submission's claim.
- Background on the three-slit term: Sorkin, https://arxiv.org/abs/gr-qc/9401003 ; "Three Slit Experiments and the Structure of Quantum Theory", https://arxiv.org/abs/0909.4787
- I did not find the exact wording with single slits, a fixed open background D and "no click" as a record. These are minor refinements of the known game, not a new result.

**Searches.**
- "Horvat Dakić Interference as an information-theoretic game parity games order of interference one-to-one correspondence"
- "third-order interference Sorkin guess parity of three bits single particle three slits open or blocked success probability 1/2 quantum theory higher-order interference"
- I read the Horvat–Dakić paper through an automated extract of its HTML version, which covered about the first three quarters. The PDF was unreadable.

**Verdict: do not keep.** It is a correct but elementary re-expression of I3 ≠ 0, and the parity-game interpretation was published in 2021.
