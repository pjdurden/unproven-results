# Every self-copying bit is conscious, has at least log 2 of experience, and all such bits experience the same thing

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [096-every-self-copying-bit-is-conscious-has-at-least-log-2-of-ex-try1.lean](096-every-self-copying-bit-is-conscious-has-at-least-log-2-of-ex-try1.lean)

## Result
Take any world, and any two of its systems that are each a single binary element copying its own state (currently ON). Then:
1. the first one has experience,
2. its quantity of experience is at least log 2 (one bit, measured in nats),
3. the two have the same quantity of experience, and
4. the two have the same quality of experience, meaning the same point in quality space.

So under IIT, the simplest possible memory element cannot lack experience. Its experience also has a fixed minimum size, and it cannot be private to that circuit. Every copy of the circuit, anywhere in the world, experiences the same thing.

## How it follows from the hypothesis
1. A self-copying bit has Φ ≥ log 2, so Φ > 0. Proof: its only admissible cut severs the self-loop. That changes both the cause and the effect repertoire of the actual state from 1 to 1/2, so each loss is at least 1 · log 2 (`bigPhi_self`, `selfLoop_phi_pos`).
2. Since Φ > 0 for system `i`, the hypothesis gives three things: `i` is conscious, its quantity equals Φ, and its quality is shared by every system causally isomorphic to it.
3. Since Φ > 0 for system `j` too, the hypothesis makes its quantity equal to its Φ.
4. The two systems are the same physical system, so their quantities are equal (Φ = Φ). Combined with step 1, the quantity of `i` is at least log 2.
5. The two systems are causally isomorphic through the identity relabelling. So the quality clause from step 2 makes their qualities equal.

## Why the hypothesis is needed
The phenomenal fields of a world are free. Consider a world where every system is a self-copying bit but system `k` has quality `fun _ => k`. In that world, the self-copying bits 0 and 1 have different qualities, so the Result fails (`needs`). Only the hypothesis ties quality to causal structure and quantity to Φ.

```lean
/-- Any two self-copying bits in a world: the first is conscious with at least
log 2 of experience, and both have identical quantity and quality of experience. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, w.sys i = selfSys → w.sys j = selfSys →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧
    w.quantity i = w.quantity j ∧ w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result: clauses 1–4 are the four conjuncts for systems i and j, both equal to `selfSys`. Two small overstatements: the title says "every self-copying bit" without the "currently ON" condition, though the body includes it. And "anywhere in the world" or "cannot be private" are rhetorical glosses, but they don't claim more than "same quality for any two copies in the same world." I accept it.
- **Why FROM_WILD is NO.** The Result just applies the hypothesis to one specific system. All the work is a model calculation that Φ(selfSys) ≥ log 2. That calculation depends on a homemade rule: in a one-element system, the "cut" severs the self-loop. That's a modelling choice. It isn't part of IIT's claim, and it's disputed in IIT 3.0/4.0, where single units and self-loops are handled differently. Once Φ > 0, the rest is close to empty:
  - Equal quantity follows from `w.sys i = w.sys j`, so the two Φ values are equal by congruence.
  - Equal quality uses the quality clause only with the identity relabelling. Two literally equal systems having equal quality is a trivial special case of "quality is intrinsic to causal structure."
  - The `needs` counterexample only shows that the phenomenal fields are free variables. It doesn't show that the wild content does any real work.
  
  So the result is "hypothesis + this system has Φ > 0 ⇒ it has the property the hypothesis promises." That's an instantiated restatement.
- **Novelty.** It's well known that IIT gives minimal systems like a photodiode or a 1-bit circuit a "wisp" of consciousness of about 1 bit. Tononi says so himself, and critics like Aaronson and Cerullo use it as a standard objection. That systems with the same causal structure have the same quality is also a standard IIT tenet (causal structure determines quality). The search found the photodiode discussion but nothing specific to a self-loop. Either way it's a variant of the textbook photodiode example, nothing new.
- **Verdict:** don't keep it.

Sources:
- [IEEE Spectrum – A bit of theory: consciousness as integrated information](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
- [Scientific American – Tononi excerpt](https://www.scientificamerican.com/article/what-is-fundamental-nature-consciousness-giulio-tononi-excerpt/)
- [Cerullo – The problem with Phi (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
- [IEP – Integrated Information Theory of Consciousness](https://iep.utm.edu/integrated-information-theory-of-consciousness/)
- [Wikipedia – Integrated information theory](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
- [Philosophy Now – The IIT of Consciousness](https://philosophynow.org/issues/121/The_Integrated_Information_Theory_of_Consciousness)
