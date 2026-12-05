# Under IIT, a one-bit self-copying element has at least one bit of experience, and all its copies share one quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [096-under-iit-a-one-bit-self-copying-element-has-at-least-one-bi-try1.lean](096-under-iit-a-one-bit-self-copying-element-has-at-least-one-bi-try1.lean)

## Result
Take any world that satisfies the hypothesis. Look at any system in that world with the same causal structure as one binary element that copies its own state and is currently ON. That system:

1. has experience,
2. has a quantity of experience of at least log 2 nats, which is one bit, and
3. has the same experiential quality as every other system in the world with that causal structure.

So under IIT, the simplest memory cell is conscious: a latch that only holds its value. Its experience is at least one bit in size. Every such latch in the world has the same phenomenal character, whatever labels its parts carry.

## How it follows from the hypothesis
1. **Rigidity of the self-loop (`iso_self_eq`).** Suppose a system `T` is causally isomorphic to the self-loop. Counting elements through the relabelling bijection `Fin 1 ≃ Fin T.n` gives `T.n = 1`. `Fin 1` has only one element, so the relabelling and its action on states are both the identity. The isomorphism equations then say directly that `T`'s mechanism is `slMech` and its state is `slState`. The remaining fields are proofs, so `T` equals the self-loop.
2. **Φ of the self-loop is at least log 2 (`bigPhi_self`).** The only admissible cut severs the self-loop, which turns the copy mechanism into a fair coin. The cause repertoire and the effect repertoire of the actual state both drop from 1 to 1/2. Each loss is therefore at least 1 · log(1/(1/2)) = log 2, so Φ is at least log 2, which is greater than 0.
3. **Apply the hypothesis.** By steps 1 and 2, the system has Φ > 0. The hypothesis then says three things: the system has experience, its quantity equals Φ (so it is at least log 2), and every causally isomorphic system has the same quality.
4. **Quality sharing.** Suppose system `j` is also isomorphic to the self-loop. By step 1, systems `i` and `j` are both exactly the self-loop. The identity relabelling makes them causally isomorphic (`iso_refl`), so step 3 gives `quality j = quality i`.

## Why the hypothesis is needed
The phenomenal fields of a world are free in the frozen file. In the world `wNo`, every system is the self-loop, which has Φ ≥ log 2, yet no system has experience. The self-loop is trivially isomorphic to itself, but `conscious 0` is `False`, so Result fails in `wNo`. The physics alone does not force experience, its size or its quality. Only the hypothesis that integrated information is consciousness does.

```lean
/-- Relabelling a system onto itself is a causal isomorphism. -/
lemma iso_refl (S : PhysSystem) : CausalIso S S :=
  ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩

/-- Any system that is causally a one-bit self-copying element (currently ON) has
experience, of quantity at least log 2 (one bit), and all such systems in the world
share a single experiential quality. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, CausalIso selfSys (w.sys i) →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧
    ∀ j : ℕ, CausalIso selfSys (w.sys j) → w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`. Any system causally isomorphic to the ON self-copying element is conscious, has quantity ≥ log 2 (log 2 nats is one bit), and shares one quality with every other such system. The phrase "simplest memory cell is conscious" is commentary, but it does not overclaim.
- **Not from the wild part.** `Result` is the hypothesis applied to one hand-built system. Showing Φ(selfSys) ≥ log 2 is pure arithmetic on the model, and the hypothesis only turns "Φ > 0" into "conscious, quantity = Φ". The quality clause is trivial: every system isomorphic to the self-loop is equal to it, so the hypothesis's own isomorphism clause gives quality sharing immediately. The `wNo` argument only shows the hypothesis is needed at all. It does not show the hypothesis is doing real work.
- **Φ > 0 is a modelling choice.** The self-loop gets Φ > 0 only because the file adds a special rule for single-element systems: a cut with sources = targets that severs the self-loop. With the ordinary bipartition cuts, a one-element system has no admissible cut. So the "one bit" number is partly a choice of the model rather than a result about IIT 4.0.
- **Prior art.** The claim that simple binary devices have about one bit of Φ and are minimally conscious is well-known IIT folklore. Tononi's photodiode is described as having "Φ = 1 bit", "a wisp of consciousness, the dimmest of experiences." The self-loop or latch version adds nothing conceptually new. My search turned up nothing that analyses a self-loop specifically, but the substance is already known.
- **Verdict.** This is a special case of the hypothesis with a toy calculation. Not worth keeping.

Searches: "integrated information theory photodiode one bit consciousness simple system self-loop Phi"

Sources:
- [IEEE Spectrum – A Bit of Theory: Consciousness as Integrated Information](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
- [Scientific American – Tononi excerpt (photodiode "wisp of consciousness")](https://www.scientificamerican.com/article/what-is-fundamental-nature-consciousness-giulio-tononi-excerpt/)
- [Tononi 2004, BMC Neuroscience](https://link.springer.com/article/10.1186/1471-2202-5-42)
- [Cerullo 2015, PLOS Comp Bio (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
- [IEP – Integrated Information Theory of Consciousness](https://iep.utm.edu/integrated-information-theory-of-consciousness/)
