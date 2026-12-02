# Under IIT, a relabelling-invariant psychophysical law determines every conscious system's experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [096-under-iit-a-relabelling-invariant-psychophysical-law-determi-try3.lean](096-under-iit-a-relabelling-invariant-psychophysical-law-determi-try3.lean)

## Result
In any world where the hypothesis holds, there is a single law Q. It takes any physical system and returns a point in quality space. Q gives the same answer for any two systems that are the same up to relabelling their elements. This holds for every possible system, not only the ones in the world. Every system in the world with Φ > 0 then satisfies three things:
- it has experience,
- the quantity of that experience is its Φ,
- the quality of that experience is exactly Q of its physical system.

So the phenomenal facts of every integrated system are a function of its causal structure up to relabelling. This is a supervenience law. It is not just a constraint between pairs of systems, and it does not depend on which world you are in.

## How it follows from the hypothesis
1. Causal isomorphism is reflexive (use the identity relabelling). It is symmetric: invert the relabelling `e` and rewrite with `e (e⁻¹ j) = j` and `(y ∘ e) ∘ e⁻¹ = y`. It is transitive: compose the relabellings and chain the mechanism equations.
2. Define the law. For a system S, look for a system i in the world with Φ > 0 that is causally isomorphic to S. If one exists, pick one and set Q(S) to the quality of i. Otherwise set Q(S) = 0.
3. Q is invariant. Suppose S ≅ T. By step 1, S has a Φ > 0 isomorphic partner exactly when T does. If neither has one, both values are 0. If both do, call the chosen partners i and j. Then sys i ≅ S ≅ T ≅ sys j, so sys i ≅ sys j by transitivity and symmetry. The quality clause of the hypothesis, applied at i (which has Φ > 0), gives quality j = quality i.
4. Q is correct on the world. Take a system i with Φ > 0. It is its own partner (reflexivity), so Q(sys i) is the quality of some chosen c with Φ > 0 and sys c ≅ sys i. The quality clause at c gives quality i = quality c = Q(sys i). The experience and quantity parts come straight from the hypothesis at i.

## Why the hypothesis is needed
Take a world where every system is the same self-copying bit (Φ ≥ log 2 > 0). Each system has experience and quantity Φ, but system k has quality constantly equal to k. Any law Q would have to send that one physical system to quality 0 (from system 0) and also to quality 1 (from system 1), which is impossible. Only the claim that quality is intrinsic to causal structure rules out such a world.

```lean
open Classical

/-- A psychophysical law for world `w`: a quality assignment `Q` on all physical
systems that is invariant under relabelling elements, and that fixes the experience,
its quantity (Φ) and its quality (`Q`) of every integrated system in `w`. -/
def PsychophysicalLaw (w : World) (Q : PhysSystem → (ℕ → ℝ)) : Prop :=
  (∀ S T : PhysSystem, CausalIso S T → Q S = Q T) ∧
  ∀ i : ℕ, 0 < bigPhi (w.sys i) →
    w.conscious i ∧ w.quantity i = bigPhi (w.sys i) ∧ w.quality i = Q (w.sys i)

/-- The phenomenal facts of all integrated systems supervene on causal structure. -/
def Result (w : World) : Prop :=
  ∃ Q : PhysSystem → (ℕ → ℝ), PsychophysicalLaw w Q
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English says more than the Lean Result does, in three places.
  1. "It does not depend on which world you are in" is false. `Result w` is `∃ Q, PsychophysicalLaw w Q`, so Q is picked separately for each world. Two worlds with the same self-loop system can give it different qualities, and each gets its own Q. Nothing in the Result gives one law that works for every world.
  2. The title says the law "determines every conscious system's experience." The Result only covers systems with Φ > 0. Neither the Hypothesis nor the Result says that systems with Φ = 0 are not conscious. A world can have conscious systems with Φ = 0 whose quality is unconstrained.
  3. "Phenomenal facts … a function of causal structure" is only partly true. Quantity equals Φ, and Φ is never shown to be invariant under CausalIso. Q is defined from the world's own quality labels; it is not computed from causal structure. So "supervenience law" overstates what Q is.
- **FROM_WILD fails.** The Result restates the Hypothesis's quality clause in a different form. That clause says causally isomorphic integrated systems have equal quality. The Result says that quality factors through a CausalIso-invariant function. Getting from one to the other is a standard fact: a function that agrees on related elements passes down to the quotient. The proof uses choice to pick a representative, then checks that CausalIso is an equivalence relation. The consciousness and quantity clauses are copied over unchanged. The "Why the hypothesis is needed" counterexample only shows that the quality clause is used at all, and using it is exactly the restatement. None of IIT's actual content does any work here: what Φ is, the self-loop example, causal marginalisation. Replace `bigPhi` with any predicate and the same proof goes through.
- **NOVELTY: known.** IIT itself says that quality is the shape of the cause-effect (Φ-)structure and quantity is Φ. In other words, phenomenal properties are fully fixed by causal structure "with no additional ingredients." The Result is a weakened, relabelling-only version of that central claim. Searched: "integrated information theory quality of experience supervenes on cause-effect structure identity isomorphic systems same experience." Found that IIT 4.0 identifies experience with the Φ-structure (quality) and Φ (quantity).
- **Verdict: not worth keeping.** It overclaims, it restates the hypothesis using standard quotient mathematics, and it adds nothing to the physics.

Sources:
- [IIT 4.0 (arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787)
- [IIT 4.0, PMC](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
- [Wikipedia: Integrated information theory](https://en.wikipedia.org/wiki/Integrated_information_theory)
- [IIT: the good, the bad and the misunderstood (arXiv 2604.11482)](https://arxiv.org/pdf/2604.11482)
- [arXiv 2510.25998](https://arxiv.org/pdf/2510.25998v4)
