# A self-copying bit has at least ln 2 of experience, and all copies of it experience the same thing

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [096-a-self-copying-bit-has-at-least-ln-2-of-experience-and-all-c-try1.lean](096-a-self-copying-bit-has-at-least-ln-2-of-experience-and-all-c-try1.lean)

## Result
Take any world and any two of its systems that are each a single binary element copying its own state, currently ON. Then both have experience. Their quantities of experience are equal, and each is at least ln 2 nats (one bit). Their experiences also have the same quality, so the two copies cannot have inverted or otherwise different experiences.

## How it follows from the hypothesis
1. For the self-copying bit, the only admissible cut severs the self-loop. That cut halves the probability of the actual cause state and of the actual effect state, so both the cause loss and the effect loss are at least 1 · log(1/(1/2)) = ln 2. This gives Φ ≥ ln 2 > 0 (`bigPhi_self`, `selfLoop_phi_pos`).
2. Systems `i` and `j` are both this system, so each has Φ > 0 (`pi`, `pj`).
3. The hypothesis applied to `i` and to `j` gives: both are conscious, quantity i = Φ, and quantity j = Φ. So the two quantities are equal, and each is at least ln 2.
4. A system is causally isomorphic to itself under the identity relabelling (`causalIso_refl`). So `sys i` and `sys j` are causally isomorphic.
5. The quality clause of the hypothesis at `i` then forces quality j = quality i.

## Why the hypothesis is needed
In a World the phenomenal facts are free fields. In the world `wNo`, every system is the self-copying bit, yet no system has experience. There the Result fails at i = j = 0. Without the hypothesis, nothing ties the self-loop's Φ = ln 2 or more to experience, to how much of it there is, or to its quality.

```lean
/-- A system that is the self-copying bit (currently ON). -/
def IsSelfCopier (S : PhysSystem) : Prop := S = selfSys

def Result (w : World) : Prop :=
  ∀ i j : ℕ, IsSelfCopier (w.sys i) → IsSelfCopier (w.sys j) →
    (w.conscious i ∧ w.conscious j) ∧
    w.quantity i = w.quantity j ∧
    Real.log 2 ≤ w.quantity i ∧
    w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: 1. **Match.** The English says the same thing as Result. Both systems are conscious, their quantities are equal, each quantity is at least ln 2, and their qualities are equal. The restriction to the self-copier that is currently ON is stated in the English. "ln 2 nats (one bit)" is correct. "Cannot have inverted experiences" just means the qualities are equal, so it adds nothing. The one blemish is the headline's "at least ln 2 of experience", which leaves out the unit. That is wording, not a substantive overclaim.

2. **From the wild part: no.** Result is the Hypothesis applied to one concrete system it was built to cover. The only non-trivial content is the bound Φ(selfSys) ≥ ln 2. That bound comes from the file's own simplified definition of Φ: the cut changes probability 1 into ½, so log 2 falls out. It is a property of the model, not physics. After that, the Hypothesis is used directly: Φ > 0 gives consciousness and quantity = Φ.
   - "Quantities are equal" holds because sys i = sys j, so both quantities equal the same Φ.
   - "Qualities are equal" uses the isomorphism clause on two systems that are literally the same object, via the identity map. That is the weakest possible use of the clause, a pure special case.
   - Nothing beyond the Hypothesis's own wording is learned about the world.

   There is also a modelling caveat that further weakens any reading of this as "IIT says a self-loop has Φ ≥ ln 2". In real IIT 3.0/4.0 a single unit with a self-loop is handled differently. Single units are generally not complexes, and the partition rules differ. So the number ln 2 belongs to this file's toy definition.

3. **Novelty: known.** That IIT gives simple circuits nonzero, definite consciousness is the textbook consequence and objection. It is already in the hypothesis's own "Why wild" line, and in Aaronson's critique of trivially conscious, low-complexity systems. Feedback as a requirement for Φ > 0 is in Hanson & Walker (2019). My one search turned up no result giving the specific ln 2 bound for a single self-copying element. That number comes from this toy model, so it doesn't make the result novel physics.

Verdict: not worth keeping. It is a restatement or special case of the hypothesis, plus a toy calculation.

Sources:
- [Wikipedia – Integrated information theory](https://en.wikipedia.org/wiki/Integrated_information_theory)
- [IEP – Integrated Information Theory of Consciousness](https://iep.utm.edu/integrated-information-theory-of-consciousness/)
- [Integrated Information in Discrete Dynamical Systems (Balduzzi & Tononi 2008)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2386970)
- [IIT and Isomorphic Feed-Forward Philosophical Zombies](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC7514377/)
- [A Neuronal Noise Critique of IIT](https://arxiv.org/pdf/2112.03151)
