# Under IIT, experience has no threshold: a bit that copies itself with any fidelity p > 1/2 is conscious, with an amount of experience between p·log(2p) and 2p − 1

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [096-under-iit-experience-has-no-threshold-a-bit-that-copies-itse-try3.lean](096-under-iit-experience-has-no-threshold-a-bit-that-copies-itse-try3.lean)

## Result
Take one binary element that copies its own state with fidelity p. If it is ON it stays ON with probability p, and if it is OFF it turns ON with probability 1 − p. The element is currently ON. In every world where Hypothesis holds, every system that is this element with 1/2 < p ≤ 1 has experience. The quantity q of that experience satisfies

  0 < p·log(2p) ≤ q ≤ 2p − 1.

When p = 1/2 the element is a fair coin. As p falls toward 1/2, the amount of experience goes continuously to 0, but it never becomes 0. So there are conscious systems whose experience is smaller than any ε > 0 (take p < 1/2 + ε/2), and their mechanisms differ from pure noise by less than ε. Under IIT, having experience is all-or-nothing, but its amount fades without limit. No physical threshold separates conscious systems from unconscious ones, no matter how weak their causal power is.

## How it follows from the hypothesis
1. `nz_sum`, `nz_reach`: the two values of the mechanism add up to 1, so the ON state is reachable and the cause repertoire's normaliser is 1.
2. `cut_nz`: the only admissible cut is M = {0}, which cuts the self-loop. It replaces the mechanism by its average, which is 1/2 in every state.
3. `Cn`, `Cn'`, `En`, `En'`: for the actual state, the intact cause and effect repertoires both equal p, and the cut ones both equal 1/2.
4. `phiCut_nz_lower`, `bigPhi_nz_lower`: the intrinsic difference is at least its value at the actual state, p·log(p/(1/2)) = p·log(2p). This holds for the cause side and the effect side, so it holds for their minimum. That makes Φ ≥ p·log(2p), which is positive when p > 1/2.
5. `xlogx_bound`: for a ≥ 0, a·log(2a) ≤ a(2a − 1), using log y ≤ y − 1.
6. `eff_upper`: the effect loss is a supremum over two states. The ON state contributes at most p(2p − 1), which is at most 2p − 1. The OFF state contributes at most (1 − p)(1 − 2p), which is at most 0. So the effect loss is at most 2p − 1.
7. `bigPhi_nz_upper`: Φ is an infimum, so it is at most the loss of the single admissible cut. That loss is a minimum, so it is at most the effect loss, which is at most 2p − 1.
8. `main`: from step 4, Φ > 0, so Hypothesis applies. It gives experience and quantity = Φ, and steps 4 and 7 then bound the quantity on both sides.

## Why the hypothesis is needed
In the World structure, `conscious` and `quantity` are free fields. The world in `needs` has every system equal to the 3/4-fidelity element and declares none of them conscious. The physics is unchanged there, and Φ is still positive, yet the Result fails. Only the claim that integrated information is experience turns the two-sided bound on Φ into a claim about consciousness. That claim also gives the no-threshold conclusion: if experience is fixed by Φ alone, then a causal effect that is arbitrarily close to noise still counts as experience.

```lean
/-- A noisy self-copying bit: it stays ON with probability `p`, and turns ON from
OFF with probability `1 - p`. -/
def nzMech (p : ℝ) (_i : Fin 1) (x : St 1) : ℝ := if x 0 then p else 1 - p

lemma nz_sum (p : ℝ) : ∑ z : St 1, nzMech p 0 z = 1 := by
  rw [sum_St1]
  first
  | (simp [nzMech]; done)
  | (simp [nzMech]; ring)

lemma nz_nonneg (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (i : Fin 1) (x : St 1) :
    0 ≤ nzMech p i x := by
  unfold nzMech; split_ifs <;> linarith [hp.1, hp.2]

lemma nz_le_one (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (i : Fin 1) (x : St 1) :
    nzMech p i x ≤ 1 := by
  unfold nzMech; split_ifs <;> linarith [hp.1, hp.2]

lemma nz_reach (p : ℝ) : 0 < ∑ a : St 1, tpmOf (nzMech p) a slState := by
  simp only [tpm_sl, nz_sum]
  norm_num

/-- The noisy self-copying bit with fidelity `p`, currently ON. -/
abbrev noisySys (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : PhysSystem :=
  { n := 1
    mech := nzMech p
    mech_nonneg := nz_nonneg p hp
    mech_le_one := nz_le_one p hp
    state := slState
    reachable := nz_reach p }

/-- No threshold for experience: every self-copying bit with fidelity above chance
is conscious, and its quantity of experience lies between `p log 2p` and `2p - 1`,
so it shrinks to zero as the fidelity approaches a fair coin. -/
def Result (w : World) : Prop :=
  ∀ (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1), 1 / 2 < p → ∀ i : ℕ, w.sys i = noisySys p hp →
    w.conscious i ∧ 0 < w.quantity i ∧
    p * Real.log (2 * p) ≤ w.quantity i ∧ w.quantity i ≤ 2 * p - 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says only this: for a single noisy self-copying bit with 1/2 < p ≤ 1, in the current state ON, the system is conscious, its quantity is positive, and p·log(2p) ≤ quantity ≤ 2p − 1. The two-sided bound is stated faithfully in the English. The English then claims more than `Result` does:
  - "No physical threshold separates conscious systems from unconscious ones, no matter how weak their causal power is." `Result` says nothing about unconscious systems or about systems in general. It covers one family of one-element systems.
  - "Goes continuously to 0." `Result` does not state continuity. You only get the limit by squeezing the two bounds.
  - "Their mechanisms differ from pure noise by less than ε." This is commentary, not part of `Result`.
  - "Under IIT, having experience is all-or-nothing." This is not in `Result`.

  The headline and step list match. The "Result" section's conclusions go beyond the Lean.
- **FROM_WILD.** All the real content is a calculation of Φ for a noisy copy gate. That calculation uses only the file's own definitions: the cut replaces the mechanism with its 1/2 average, the intrinsic difference at the actual state gives p·log(2p), and log y ≤ y − 1 gives 2p − 1. That is plain mathematics inside the modelling choices. The hypothesis does one trivial job: it turns "Φ > 0" into "conscious" and sets "quantity = Φ". Its third clause, quality under causal isomorphism, is never used. The "no threshold" conclusion is just the hypothesis restated ("any system with nonzero Φ has experience"). The source entry even lists it as the hypothesis's own "why wild": "simple circuits are slightly conscious." So the hypothesis is applied to one instance and adds nothing beyond relabelling Φ. The lemma `needs` only shows that the World fields are free. It does not show the hypothesis does any real work.
- **NOVELTY.** It is a standard point of IIT, raised by its authors and its critics alike, that minimal systems have tiny but nonzero Φ and therefore minimal experience, with no cutoff. Tononi's 2004 paper discusses the 1-bit photodiode. Koch and Tononi wrote a 2013 essay titled "Can a photodiode be conscious?". IIT critiques such as Cerullo 2015 and Aaronson's attack the same graded, no-threshold consequence. The specific bounds p·log(2p) ≤ Φ ≤ 2p − 1 come from this file's simplified Φ (a single cut, with the intrinsic difference taken at the max state). They are a routine exercise and have no physical significance beyond this model. My search did not turn up a source that states the no-threshold claim in those words. Its status as known rests on the papers above and on the hypothesis entry itself.
- **Verdict:** not worth keeping. It is a worked example of Φ for one toy system with the hypothesis's own slogan attached, and the English overstates what was proved.

Sources:
- [Tononi 2004, BMC Neuroscience](https://link.springer.com/article/10.1186/1471-2202-5-42)
- [Can a photodiode be conscious? (Koch & Tononi)](https://centerforsleepandconsciousness.psychiatry.wisc.edu/wp-publications/rn433)
- [The Problem with Phi: A Critique of IIT (Cerullo 2015)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC4574706/)
- [IEP: Integrated Information Theory of Consciousness](https://iep.utm.edu/integrated-information-theory-of-consciousness/)
- [Wikipedia: Integrated information theory](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
