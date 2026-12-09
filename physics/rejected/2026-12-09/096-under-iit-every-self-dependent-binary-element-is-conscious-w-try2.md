# Under IIT, every self-dependent binary element is conscious, with more than zero and at most one bit of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [096-under-iit-every-self-dependent-binary-element-is-conscious-w-try2.lean](096-under-iit-every-self-dependent-binary-element-is-conscious-w-try2.lean)

## Result
Take any physical system made of one binary element whose probability of turning ON depends on its own current state, by any amount and with any level of noise. Under the hypothesis, that system has experience, and its quantity of experience q satisfies 0 < q ≤ log 2 (at most one bit).

This covers a whole continuum of stochastic mechanisms. The latch is only one point in it. The result also gives two bounds. The lower bound means there is no threshold: any self-dependence at all, however small, gives experience. The upper bound means no one-element mechanism can carry more than one bit of experience.

## How it follows from the hypothesis
1. **One cut.** A one-element system has exactly one admissible cut, `M = univ`, so Φ equals the loss under that cut (`bigPhi_one`). Under that cut, the mechanism becomes the constant c = (a+b)/2, where a and b are the ON-probabilities from the ON and OFF states (`cutOne`).
2. **Positivity lemma.** Suppose two repertoires on one bit have equal total mass, differ at ON, and the cut one Q is positive everywhere. Then there is a state where P > Q > 0, so P·log(P/Q) > 0 and the intrinsic difference is positive (`idiff_pos1`).
3. **Ceiling lemma.** Suppose 0 ≤ P ≤ 1 and P ≤ 2Q everywhere. Then each term P·log(P/Q) is at most P·log 2, which is at most log 2, so the intrinsic difference is at most log 2 (`idiff_le1`).
4. **Effect side.** The intact repertoire is (m, 1−m), where m is a or b. The cut repertoire is (c, 1−c). If a ≠ b, then 0 < c < 1 and m ≠ c, so step 2 gives a positive loss. Since a and b both lie in [0,1], we get m ≤ a+b = 2c and 1−m ≤ 2(1−c), so step 3 gives a loss of at most log 2.
5. **Cause side.** Split on the current state. The intact repertoire is a/(a+b), b/(a+b), or the analogue with 1−a and 1−b. The cut repertoire is exactly 1/2 for each state. Since a ≠ b, the intact repertoire is not 1/2, so step 2 gives a positive loss. Self-dependence also makes the state reachable automatically.
6. **Bounds on Φ.** Φ is the minimum of the cause and effect losses, so 0 < Φ ≤ log 2 (`core`, `oneBit_phi`).
7. **Applying the hypothesis.** Because Φ > 0, the Hypothesis says the system is conscious and its quantity equals Φ. Step 6 then gives 0 < quantity ≤ log 2.

## Why the hypothesis is needed
In a World, the phenomenal fields (`conscious`, `quantity`) are free. The world `wNo` contains only self-copying latches. These satisfy `OneBit`, but none of them is conscious and their quantity is 0, so Result fails there. Only the identification of experience with Φ turns the causal computation into a fact about experience.

```lean
open Classical

/-- A one-element system whose update depends on its own state: the probability of
being ON next differs between the ON and OFF current states. -/
def OneBit (S : PhysSystem) : Prop :=
  ∃ _h : S.n = 1, ∀ j : Fin S.n, S.mech j (fun _ => true) ≠ S.mech j (fun _ => false)

/-- Every self-dependent single binary element is conscious, with a quantity of
experience strictly positive and at most log 2 (one bit). -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, OneBit (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i ∧ w.quantity i ≤ Real.log 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH.** On its own scope the formal Result is stated correctly. For every system with n = 1 whose mechanism takes different values on the ON and OFF states, the system is conscious and 0 < quantity ≤ log 2. Since log 2 nats is one bit, the headline is fine. The prose then says more than Result does. "No one-element mechanism can carry more than one bit of experience" covers all one-element systems, including those where a = b. For those, Φ = 0, the Hypothesis says nothing, and quantity is a free field that can be any value. The theorem only bounds self-dependent elements. The English also treats log 2 as a physical ceiling on experience. In fact it comes from this file's simplified Φ: a system-level max of P·log(P/Q), one cut, a uniform prior. It is not IIT 4.0's Φ, so "one bit" belongs to the toy model and not to IIT. Because the gloss claims more than the theorem, I'm answering NO.

**FROM_WILD.** All the real content is ordinary mathematics about the model's own definitions:
- there is only one admissible cut when n = 1
- the cut mechanism is the constant (a+b)/2
- the positivity and ceiling lemmas for the intrinsic difference
- reachability follows from a ≠ b

The Hypothesis is used once, as modus ponens: Φ > 0 gives conscious and quantity = Φ. The quality clause is never used. The result is a special case of the hypothesis's own "why wild" line ("simple circuits are slightly conscious") applied to a family where Φ has been computed. The `wNo` argument only shows that the phenomenal fields are free. It doesn't make the hypothesis's role more than decorative. This is a restatement or special case plus a calculation, so NO.

**NOVELTY.** Tononi's 2004 paper (BMC Neuroscience 5:42) already gives the canonical example: a photodiode, a single binary discriminator, has about 1 bit of integrated information and therefore a minimal experience. Tononi repeats it in the 2008 "Provisional Manifesto" and in PHI (2012), where it is called "the dimmest of experiences, one bit". The idea that a minimal self-dependent element is slightly conscious with at most ~1 bit is a textbook IIT talking point. Extending it from a deterministic latch to stochastic mechanisms with a ≠ b is a routine calculation in a non-standard Φ, not a new physical claim. Search used: "Tononi 2004 photodiode integrated information one bit consciousness".

**Verdict:** don't keep it. It's a proved special case of the hypothesis's own slogan, the log 2 ceiling comes from the simplified Φ, and the English overstates the bound.

Sources:
- [Tononi 2004, BMC Neuroscience (PMC)](https://pmc.ncbi.nlm.nih.gov/articles/PMC543470/)
- [Tononi 2004, BMC Neuroscience (BioMed Central)](https://www.biomedcentral.com/1471-2202/5/42)
- [Tononi 2008, Provisional Manifesto (typeset.io PDF)](https://typeset.io/pdf/consciousness-as-integrated-information-a-provisional-2syvfxuko6.pdf)
- [Scientific American excerpt from PHI](https://www.scientificamerican.com/article/what-is-fundamental-nature-consciousness-giulio-tononi-excerpt/)
- [Integrated information theory (Wikipedia)](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
