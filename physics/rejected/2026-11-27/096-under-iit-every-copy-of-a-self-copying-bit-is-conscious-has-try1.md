# Under IIT, every copy of a self-copying bit is conscious, has at least one bit of experience, and all copies share one quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [096-under-iit-every-copy-of-a-self-copying-bit-is-conscious-has-try1.lean](096-under-iit-every-copy-of-a-self-copying-bit-is-conscious-has-try1.lean)

## Result
Take any world, and any two systems in it that are each the one-element self-copying circuit (a single binary element whose next state copies its current state, now ON). Then:
1. each of them has experience;
2. the amount of that experience is at least ln 2 nats, which is one full bit;
3. the two have exactly the same quality of experience.

So a one-bit memory cell is not "a little bit" conscious in some vague sense. Under IIT it carries a definite amount of at least one bit, and every copy of it in the universe has the same experience.

## How it follows from the hypothesis
1. Suppose systems `i` and `j` are both the self-copying circuit. Then Φ(`sys i`) equals Φ of the self-loop, and that value is positive (`selfLoop_phi_pos`). The reason is that the only admissible cut severs the self-loop. That replaces the deterministic repertoires (probability 1) with uniform noise (probability 1/2) on both the cause side and the effect side.
2. Since Φ > 0, the hypothesis gives three things: system `i` has experience, its quantity equals its Φ, and its quality is shared by every system causally isomorphic to it.
3. The quantity equals Φ(self-loop), and Φ(self-loop) ≥ ln 2 (`bigPhi_self`). The bound holds because the intrinsic difference at the actual state is 1 · log(1/(1/2)) = ln 2 for both the cause and the effect repertoire. Φ takes the minimum of the two over the single cut, so the minimum is still ln 2.
4. Systems `i` and `j` are causally isomorphic: the identity relabelling matches their mechanisms and their states. By the quality clause, `quality j = quality i`.

## Why the hypothesis is needed
Nothing in the physics constrains the phenomenal fields. Take the world `wNo`, where every system is the self-copying circuit but none has experience. Systems 0 and 0 are both the self-loop, yet system 0 is not conscious, so the Result fails there. Only the IIT identity turns a positive Φ into experience, sets the amount to Φ, and makes quality depend only on causal structure.

```lean
/-- Every system in the world that is the one-element self-copying circuit has
experience, at least ln 2 nats (one bit) of it, and all such copies share the same
quality. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, w.sys i = selfSys → w.sys j = selfSys →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧ w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The numbered items 1–3 do match `Result`: each copy is conscious, its quantity is at least ln 2 nats (which is 1 bit), and any two copies have equal `quality`. The commentary claims more than that. "Every copy of it in the universe has the same experience" goes beyond `Result`, which only says two copies in the same `World` have equal `quality`. Calling the circuit "not a little bit conscious… carries a definite amount" also reads more into it than a lower bound gives. And the "one full bit" figure belongs to this simplified Φ, not to IIT: a cut that severs the self-loop of a one-element system, an intrinsic difference that takes only the largest term, and min(cause, effect) over a single cut. Real IIT 4.0 gives different numbers and has different conditions for what counts as a complex. Because I'm unsure, the answer is NO.
- **FROM_WILD:** `Result` just applies `Hypothesis` to one system, `selfSys`. All the actual work is the calculation Φ(selfSys) ≥ ln 2, which is ordinary arithmetic inside the model's own definition of Φ. The hypothesis then turns Φ > 0 into consciousness and quantity = Φ with no further reasoning. The quality clause is close to empty: two systems that both equal `selfSys` are linked by the identity relabelling, so `quality i = quality j` comes straight from the hypothesis's own clause. This is a special case of the hypothesis plus a calculation of the model's Φ, not a consequence of the wild part.
- **NOVELTY:** The idea that IIT makes a minimal one-bit system "minimally conscious" with Φ of about 1 bit is the standard photodiode example from Tononi's 2008 "Provisional Manifesto." Critics have discussed it repeatedly. The specific self-loop calculation is new only as a modelling detail. Searches: "IIT photodiode one bit integrated information conscious Tononi 2004 single element self-loop Φ".
- **Verdict:** Not worth keeping. It is a worked instance of the hypothesis using a toy Φ, and the "1 bit" number depends on how this file defines Φ.

Sources:
- [Philosophy Now – The Integrated Information Theory of Consciousness](https://philosophynow.org/issues/121/The_Integrated_Information_Theory_of_Consciousness)
- [The Problem with Phi: A Critique of IIT (PMC4574706)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC4574706/)
- [An Integration of IIT with Fundamental Physics (arXiv:1407.4706)](https://arxiv.org/pdf/1407.4706)
- [Making Sense of Consciousness as Integrated Information (arXiv:1807.02103)](https://arxiv.org/pdf/1807.02103)
- [Wikipedia – Integrated information theory](https://en.wikipedia.org/wiki/Integrated_information_theory)
