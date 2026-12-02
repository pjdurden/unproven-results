# A one-bit self-copying memory has at least one bit of experience, and all its copies share one quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [096-a-one-bit-self-copying-memory-has-at-least-one-bit-of-experi-try1.lean](096-a-one-bit-self-copying-memory-has-at-least-one-bit-of-experi-try1.lean)

## Result
Take any world in which some systems are the minimal one-bit memory: a single binary element, currently ON, whose next state copies its current state. Every such system has experience. The amount of that experience is at least log 2 nats, which is one bit. Any two such systems in the world have exactly the same quality of experience, whatever the rest of the world contains.

## How it follows from the hypothesis
1. Compute Φ for the self-loop. The system has one element, so the only admissible cut is M = {0}. That cut severs the self-loop and replaces the element's input with uniform noise, so the cut mechanism is 1/2 for every input.
2. Before the cut, the cause repertoire and the effect repertoire both give probability 1 to the ON state. After the cut, both give it 1/2. So each intrinsic difference is at least 1 · log(1/(1/2)) = log 2, and their minimum φ is at least log 2. Taking the infimum over the single cut gives Φ ≥ log 2 > 0 (`bigPhi_self`, `selfLoop_phi_pos`).
3. If `w.sys i` is the self-loop, then Φ(`w.sys i`) > 0. The hypothesis then says system i is conscious and that its quantity equals Φ. By step 2, that quantity is at least log 2.
4. Any system is causally isomorphic to itself, using the identity relabelling. If `w.sys i` and `w.sys j` are both the self-loop, they are therefore causally isomorphic. The quality clause of the hypothesis, applied at i (which has Φ > 0 by step 3), then gives quality j = quality i.

## Why the hypothesis is needed
The phenomenal fields of a `World` are free. In the world `wNo`, every system is the self-loop (Φ ≥ log 2), yet no system has experience and every quantity is 0. The Result fails there, so physics alone does not produce the conclusion. The hypothesis is what links the computed Φ to the facts about experience. The physical work, showing that this tiny circuit has Φ of at least one bit, is what turns that link into a definite lower bound on experience.

```lean
/-- A system is the minimal one-bit self-copying memory. -/
def IsSelfLoop (S : PhysSystem) : Prop := S = selfSys

/-- Every one-bit self-copying memory in the world has experience, of at least one bit
(log 2 nats), and all such memories share the same quality of experience. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, IsSelfLoop (w.sys i) → IsSelfLoop (w.sys j) →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧ w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`. "Currently ON" matches `slState`. "At least one bit" means log 2 nats, which matches `Real.log 2 ≤ w.quantity i`. "All copies share one quality" matches `w.quality i = w.quality j`. It adds no extra claim.
- **From the wild part: no. The hypothesis is only instantiated.** `Result` is `Hypothesis` applied to one system, selfSys, plus a toy Φ calculation (`bigPhi_self`).
  - The only physics is the Φ ≥ log 2 bound. It is plain arithmetic on a model chosen for this file. With one element, the only allowed cut is M = univ. That cut breaks the element's link to itself, so the cut mechanism is 1/2, and log(1/(1/2)) = log 2. Most of the "one bit" comes from that modelling choice (IIT's own handling of a single unit with a self-loop is less clear-cut), not from the hypothesis.
  - The quality clause is trivial. If `w.sys i = w.sys j = selfSys`, the identity relabelling makes them causally isomorphic, so the hypothesis gives equal quality immediately. Nothing about "quality is intrinsic to causal structure" is used beyond reflexivity.
  - `wNo` only shows that the hypothesis is not redundant. It does not show that the result says anything new. Overall this is a special case: "a system with Φ > 0 is conscious, with quantity Φ."
- **Novelty: known.** Tononi's 2004 paper already gives the matching textbook example: a photodiode with a two-state repertoire, worth 1 bit, which is minimally conscious. His 2012 book *PHI* describes the photodiode's experience as "the dimmest of experiences, one bit." The claim that tiny circuits are slightly conscious is also a standard objection to IIT (Aaronson, Cerullo 2015).
- Search: "Tononi 2004 photodiode integrated information 1 bit consciousness".
- **Verdict:** don't keep it. It is a decorative instance of the hypothesis that IIT's founding paper already made.

Sources:
- [Tononi 2004, BMC Neuroscience (PMC543470)](https://pmc.ncbi.nlm.nih.gov/articles/PMC543470/)
- [Tononi 2004 (BMC Neurosci PDF)](https://bmcneurosci.biomedcentral.com/track/pdf/10.1186/1471-2202-5-42)
- [Cerullo 2015 critique, PLOS Comp Biol (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
- [Tononi PHI excerpt, Scientific American](https://www.scientificamerican.com/article/what-is-fundamental-nature-consciousness-giulio-tononi-excerpt/)
- [Balduzzi & Tononi 2008 (PMC2386970)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2386970)
