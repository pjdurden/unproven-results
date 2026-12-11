# Any single binary element whose next state depends on its own current state, however weakly, is conscious

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [096-any-single-binary-element-whose-next-state-depends-on-its-ow-try3.lean](096-any-single-binary-element-whose-next-state-depends-on-its-ow-try3.lean)

## Result
Take any physical system made of one binary element. Suppose the probability that it turns ON at the next step is not the same for its two current states. The difference can be as small as you like, the element can be noisy, and it can be in either current state. Then the element has experience, and the quantity of that experience is strictly positive.

Examples include a memory bit, an inverter, and a coin that is very slightly sticky. In every one of these cases, Φ is positive at every reachable state. The hypothesis turns that physical fact into a phenomenal one.

## How it follows from the hypothesis
1. **Reduce to one bit.** Let the mechanism be p. Write pT and pF for its ON-probabilities in states ON and OFF. The hypothesis says the mechanism is not constant, so pT ≠ pF (`dep_ne`).
2. **The only cut.** In a one-element system, the only admissible cut has sources equal to the whole system. Cutting replaces the mechanism by the constant a = (pT+pF)/2 (`cut1`).
3. **Cause side.** Let g(x) be the probability of reaching the current state s from x. Reachability gives g(ON) + g(OFF) > 0. After the cut, every prior state reaches s with probability exactly (g(ON)+g(OFF))/2. So the cut cause repertoire is uniform, equal to 1/2 everywhere (`cutTpm`, `hQ`). Since pT ≠ pF, we have g(ON) ≠ g(OFF) (`g_ne`). So the intact cause repertoire puts more than 1/2 on some prior state.
4. **Effect side.** Let u = p(s). Then u ≠ a, and also a ≥ u/2 and 1−a ≥ (1−u)/2 (`u_facts`). So there is a next state where the cut probability Q is positive and strictly below the intact probability P.
5. **Positive loss.** If 0 < Q(x) < P(x) at some state x, then P(x)·log(P(x)/Q(x)) > 0. The intrinsic difference is a supremum, so it is at least this term and therefore positive (`idiff_pos_of`). Applying this to both the cause and the effect side makes the minimum φ of the cut positive.
6. **From φ to Φ.** Every admissible cut equals the full cut, so Φ ≥ φ > 0 (`phi_pos_core`). This holds for every system satisfying the condition (`phi_pos_of_selfDependent`).
7. **Apply the hypothesis.** Φ > 0, so the hypothesis gives that the system is conscious and that its quantity equals Φ, which is positive (`main`).

## Why the hypothesis is needed
The phenomenal fields of a World are free. In `wNo`, every system is the self-copying bit, which meets the condition, but no system has experience. So Result fails there (`needs`). The physics only gives Φ > 0. Experience and a positive quantity follow only from IIT's claim that nonzero integrated information is experience. That claim is exactly what makes the result wild: it attributes consciousness to any self-influencing bit, even one whose self-influence is arbitrarily faint.

```lean
/-- A one-bit system whose next state depends, however weakly, on its own present
state: it has a single binary element whose ON-probability is not constant. -/
def SelfDependentBit (S : PhysSystem) : Prop :=
  S.n = 1 ∧ ∀ i : Fin S.n, ∃ x y : St S.n, S.mech i x ≠ S.mech i y

/-- Every self-influencing one-bit system has experience of positive quantity. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, SelfDependentBit (w.sys i) → w.conscious i ∧ 0 < w.quantity i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says. Take a one-element system (n = 1) whose ON-probability is not constant. Then the system has experience and its quantity is strictly positive. The extra lines ("Φ > 0 at every reachable state", the memory bit, inverter and sticky coin examples) describe the proof and don't strengthen the claim. Every PhysSystem must have a reachable current state by definition, so "in either current state" is covered.
- **Not from the wild part.** Result is the hypothesis applied to one class of systems. All the real work is a physics/maths lemma: in this simplified Φ, every one-bit system whose mechanism depends on its own state has Φ > 0. The hypothesis is used once, as written: Φ > 0 gives "conscious" and "quantity = Φ > 0". It is never combined with anything else. The quality/isomorphism clause is never used.
  - The positive Φ also depends on a modelling choice. When n = 1, the file allows a "cut" that severs the element's own self-loop. That is a special-case convention. Standard IIT treats a single unit more carefully, and a different convention could make this Φ zero.
  - So the "wildness" is just IIT's well-known slogan that a minimal system has a little consciousness, restated for a family of one-bit systems.
- **Known.** "A single binary element has nonzero Φ, so it has a sliver of experience" is the classic photodiode example from Tononi and Koch. There a photodiode is a complex with Φ = 1 bit and is "minimally conscious". Critics have discussed this example at length as a reductio of IIT. Allowing arbitrarily weak or noisy self-dependence doesn't add anything new: it is the obvious continuity extension of the same point.
- Searches: "IIT single unit self-loop integrated information positive photodiode Tononi".
- Sources:
  - [IEEE Spectrum: A bit of theory – consciousness as integrated information](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
  - [Koch & Tononi, "Can a photodiode be conscious?"](https://centerforsleepandconsciousness.psychiatry.wisc.edu/wp-publications/rn433)
  - [Cerullo, "The Problem with Phi" (PMC4574706)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC4574706/)
  - [Wikipedia: Integrated information theory](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
- **Verdict:** not worth keeping. It is a special case of the hypothesis plus a lemma that depends on the model's conventions, and it repeats a famous known consequence of IIT.
