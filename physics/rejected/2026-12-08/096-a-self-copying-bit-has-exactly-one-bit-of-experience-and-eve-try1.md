# A self-copying bit has exactly one bit of experience, and every such bit has the same experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [096-a-self-copying-bit-has-exactly-one-bit-of-experience-and-eve-try1.lean](096-a-self-copying-bit-has-exactly-one-bit-of-experience-and-eve-try1.lean)

## Result
Take any world and any system in it that is a single binary element which copies its own state and is currently ON. Under the hypothesis, that system:
1. has experience,
2. has a quantity of experience equal to exactly log 2 nats, which is one bit, and
3. has the same quality of experience as every other self-copying bit in the world.

The hypothesis on its own only says that the quantity equals Φ. Here Φ is never computed in closed form, and the frozen file only proves that Φ is at least log 2. The result pins the quantity down exactly. Even the smallest possible feedback loop gets a definite, nonzero amount of experience: one bit.

## How it follows from the hypothesis
1. **Lower bound.** The frozen file gives `bigPhi_self`, so log 2 ≤ Φ(self-loop). As a result Φ > 0.
2. **Zero lemmas.** The intact cause repertoire gives probability 0 to the prior state OFF (`C0`). The intact effect repertoire gives probability 0 to the next state OFF (`E0`).
3. **Bounding the intrinsic difference.** Let P be 1 on ON and 0 on OFF, and let Q be 1/2 on ON. Then the intrinsic difference `idiff P Q` is at most log 2. There are only two states. ON contributes 1 · log(1/(1/2)) = log 2. OFF contributes 0 · log(...) = 0 (`idiff_le_key`).
4. **Upper bound on the one cut.** So the cause loss for the single admissible cut (the whole element, severing its self-loop) is at most log 2. The minimum of cause loss and effect loss is therefore also at most log 2 (`phiCut_le`).
5. **Upper bound on Φ.** Φ is an infimum over a finite set of cuts, so it is at most the value of that cut (`bigPhi_le`). Together with step 1, Φ = log 2 (`bigPhi_eq`).
6. **Applying the hypothesis.** Since Φ > 0, the hypothesis applies. The system is conscious, and its quantity is Φ = log 2.
7. **Same quality.** Any two self-copying bits are causally isomorphic through the identity relabelling. The hypothesis then forces their qualities to be equal.

## Why the hypothesis is needed
The phenomenal facts are free fields of a `World`. In `wNo`, every system is the self-copying bit (so Φ = log 2 > 0), yet no system has experience. The Result fails there at system 0.

```lean
/-- Every self-copying bit (the one-element self-loop, currently ON) has experience,
with quantity exactly `log 2` (one bit), and all such systems share one quality. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, w.sys i = selfSys →
    w.conscious i ∧ w.quantity i = Real.log 2 ∧
    (∀ j : ℕ, w.sys j = selfSys → w.quality j = w.quality i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim and Result agree. Both say the self-copying bit is conscious, its quantity equals log 2 nats (one bit), and every self-copying bit in the world has the same quality. The English adds nothing beyond that.
- **Not from the wild part.** Result is just the hypothesis applied to one hard-coded system, plus some arithmetic. All the actual work is showing Φ(selfSys) = log 2, and that is plain math about finite sums and logs inside the model. Here are the three parts of Result:
  - "Conscious" is the hypothesis's first conjunct, used at a system that already has Φ > 0.
  - "Quantity = log 2" is the second conjunct, "quantity = Φ", with Φ computed by hand. The computation needs one modelling convention: Lean's `0 * log 0 = 0` makes the OFF state contribute nothing.
  - "Same quality" is the third conjunct with the identity relabelling plugged in. Any two systems equal to `selfSys` are trivially isomorphic, so this part is purely decorative.
  
  Result says nothing about IIT beyond the hypothesis itself. A tighter lower bound on Φ is not new physics.
- **Novelty.** A one-element binary system carrying 1 bit is the textbook IIT example. Tononi 2004 uses a binary photodiode carrying 1 bit, and the "minimal feedback loop is minimally conscious" reading is standard IIT folklore. Some of this comes from the search summary (photodiode, 1 bit); I did not open the paper.
- **Verdict.** Discard. It is the hypothesis applied to one textbook example, plus a computation from the model's own definitions.

Sources:
- [Tononi 2004, BMC Neuroscience (PMC543470)](https://pmc.ncbi.nlm.nih.gov/articles/PMC543470/)
- [Tononi 2004, BMC Neuroscience (BioMed Central)](https://www.biomedcentral.com/1471-2202/5/42)
- [Tononi 2008, Biological Bulletin (PMC2386970)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2386970)
- [Cerullo 2015 critique (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
