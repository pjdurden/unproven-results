# A self-copying bit has at least one bit of experience, and all its copies share it

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [096-a-self-copying-bit-has-at-least-one-bit-of-experience-and-al-try1.lean](096-a-self-copying-bit-has-at-least-one-bit-of-experience-and-al-try1.lean)

## Result
Take any world. Suppose one of its systems is a single binary element that copies its own state, and that element is currently ON. Then that system has experience, and the amount is at least log 2 nats, which is one bit. Every other system in the world with the same physical makeup has the same quantity of experience and the same quality of experience.

## How it follows from the hypothesis
1. A system equal to the self-copying bit has Φ > 0. This comes from the frozen fact `selfLoop_phi_pos`: cutting the self-loop replaces a certain repertoire (probability 1) with a coin flip (probability 1/2). So both the cause loss and the effect loss are at least log 2.
2. The hypothesis applies to that system. So it is conscious, and its quantity equals Φ.
3. Φ ≥ log 2 (`bigPhi_self`), so the quantity is at least log 2.
4. Take any other system j that is also the self-copying bit. Step 1 applies to it as well, so its quantity equals the same Φ. The two quantities are therefore equal.
5. The identity relabelling is a causal isomorphism from the self-loop to itself (`selfIso`). The hypothesis says causally isomorphic systems have the same quality. So system j's quality equals system i's quality.

## Why the hypothesis is needed
The phenomenal fields of a world (`conscious`, `quantity`, `quality`) are free. Without the hypothesis, nothing links them to the causal structure. The world `wNo` fills every slot with the self-copying bit but marks every system as non-conscious. The Result fails there, which is what `needs` proves.

```lean
def Result (w : World) : Prop :=
  ∀ i : ℕ, w.sys i = selfSys →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧
    ∀ j : ℕ, w.sys j = selfSys →
      w.quantity j = w.quantity i ∧ w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English follows Result closely. Everything Result asserts is there: the system is conscious, its quantity is at least log 2, and every j with `w.sys j = selfSys` has the same quantity and quality. Calling log 2 nats "one bit" is correct. "Same physical makeup" is a loose paraphrase of literal equality `w.sys j = selfSys`, but it doesn't claim more than Result. The derivation mentions `selfIso` and `needs`, which don't appear in the file shown. That affects the proof sketch, not the claim, so it isn't a MATCH problem.
- **From the wild part.** Result is the Hypothesis applied to one concrete system. It doesn't follow from it in any deeper way.
  - "Conscious, with quantity Φ" is the Hypothesis clause, specialized to i.
  - "≥ log 2" is plain arithmetic in the model's own Φ definition (`bigPhi_self`, already in the frozen file). It says nothing about consciousness.
  - Equal quantities across copies hold only because both sides equal `bigPhi selfSys`. That is a substitution of equals.
  - Equal qualities need `CausalIso S S` (identity relabelling), which is reflexivity. The Hypothesis's quality clause is never used on a non-trivial isomorphism.
  - So Result = Hypothesis ∧ (the model computes Φ ≥ log 2 for one example). The `wNo` argument only shows the Hypothesis is not idle. It doesn't show it is used in a meaningful way.
  - The physics is also weak. A one-node self-loop is a degenerate case, and IIT 3.0/4.0 has special rules about self-loops and single units. The "directed cut of the self-loop" used here is a convention made up for the model, not the IIT 4.0 cut. That makes "≥ 1 bit" an artifact of the model, not a consequence of IIT.
- **Novelty.** Already known. Tononi's 2004 paper itself uses a binary photodiode as the simplest case and gives it 1 bit. IIT popularizations state that a simple photodiode forms a complex with Φ = 1 bit, so it is minimally conscious. A self-copying bit having ~1 bit of Φ, and so (under IIT) ~1 bit of experience, is the standard textbook example and a common objection to IIT.
- **Verdict:** I wouldn't keep this. It is a special case of the Hypothesis plus a computation that depends on the model's own conventions, and it repeats Tononi's own photodiode example.

Sources:
- [Tononi 2004, BMC Neuroscience 5:42 (PMC543470)](https://pmc.ncbi.nlm.nih.gov/articles/PMC543470/)
- [Tononi 2004, BMC Neuroscience 5:42 (PDF)](https://bmcneurosci.biomedcentral.com/track/pdf/10.1186/1471-2202-5-42)
- [IEEE Spectrum: "A Bit of Theory: Consciousness as Integrated Information"](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
- [Balduzzi & Tononi 2008 (PMC2386970)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2386970)
- [Tononi 2008, Biological Bulletin](https://www.journals.uchicago.edu/doi/reader/10.2307/25470707)
- [Cerullo 2015, "The Problem with Phi" (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
