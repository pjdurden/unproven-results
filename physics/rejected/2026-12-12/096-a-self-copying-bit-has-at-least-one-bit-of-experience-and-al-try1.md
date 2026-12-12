# A self-copying bit has at least one bit of experience, and all copies of it feel the same

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [096-a-self-copying-bit-has-at-least-one-bit-of-experience-and-al-try1.lean](096-a-self-copying-bit-has-at-least-one-bit-of-experience-and-al-try1.lean)

## Result
Take any world and any system in it that is a single binary element copying its own state, currently ON (a one-bit memory with a self-loop). The hypothesis implies three things about every such system:
1. It has experience.
2. The quantity of that experience is at least log 2, which is one bit measured in nats.
3. Every other copy of that system in the world has exactly the same quality of experience.

So the simplest possible memory element, a latch, is conscious. Its experience has a size of at least one bit, and that experience is the same in every latch.

## How it follows from the hypothesis
1. For the self-copying element, cutting the self-loop turns the certain cause repertoire and the certain effect repertoire (probability 1) into a coin flip (probability 1/2). The intrinsic difference is then at least 1 · log(1/(1/2)) = log 2 on both the cause side and the effect side. This is `phiCut_self`.
2. The only admissible cut of a one-element system is the full cut, so Φ ≥ log 2 (`bigPhi_self`). Since log 2 > 0, Φ > 0 (`selfLoop_phi_pos`).
3. Rewriting with `w.sys i = selfSys` gives `0 < bigPhi (w.sys i)`, so the hypothesis applies to system `i`. It gives three things:
   - that `i` has experience
   - that `quantity i = Φ`
   - that `i`'s quality is shared by every system causally isomorphic to it
4. Combining `quantity i = Φ` with step 2 gives quantity ≥ log 2.
5. Any other system `j` with `w.sys j = selfSys` is causally isomorphic to `i` through the identity relabelling (`iso_refl`). So `quality j = quality i`.

## Why the hypothesis is needed
Nothing in a `World` ties the phenomenal fields (conscious, quantity, quality) to the physics. The world `wNo` fills every slot with the self-copying bit, but marks each one as having no experience. Result fails there because system 0 is the self-loop and is not conscious. Only the hypothesis connects positive Φ to experience and to its size, so only the hypothesis gives the conclusion.

```lean
/-- In any world, every copy of the self-copying bit has experience. The quantity of
that experience is at least `log 2` (one bit), and all copies share one quality. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, w.sys i = selfSys →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧
    ∀ j : ℕ, w.sys j = selfSys → w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim lines up with `Result`: a self-copying bit that is currently ON is conscious, its quantity is at least log 2 nats (one bit), and every copy of it has the same quality. Two quibbles, neither fatal. First, "the simplest possible memory element, a latch, is conscious" goes beyond what `Result` says. `Result` covers only this particular deterministic one-element model in state ON, not latches in general. Second, step 5 of the derivation cites `iso_refl`, which does not appear in the file.
- **FROM_WILD.** The hypothesis is only instantiated here. `Result` is the hypothesis applied to one system, `selfSys`, plus a model-internal calculation that Φ(selfSys) ≥ log 2. That calculation is ordinary arithmetic on the modelling definitions: cutting the self-loop turns a probability of 1 into 1/2 on both the cause and effect sides. Each part of the result is something the hypothesis grants directly:
  - "conscious" is the first conjunct of the hypothesis;
  - "quantity ≥ log 2" is quantity = Φ combined with the Φ calculation;
  - "same quality" comes from the CausalIso clause. Since `w.sys j = w.sys i`, the identity relabelling is enough to trigger it.

  Nothing in the result relies on the wild claim beyond restating it for one case. The `wNo` argument only shows that the phenomenal fields are unconstrained free variables, which was true by construction. The single-element case is also odd as an IIT example. Real IIT 4.0 does not apply this "cut the self-loop of a one-element system" rule. Here the authors chose the admissible cut so that the answer comes out positive.
- **NOVELTY.** This is a textbook IIT example. Tononi's own minimal case is a photodiode with 2 states and Φ = 1 bit, which he describes as "minimally conscious" with "the dimmest of experiences, one bit." That is essentially the same claim. Critics also use it as a standard reductio: under IIT, simple circuits are slightly conscious. The search turned up no source on the exact single-element self-loop model, but the content of the result is already well known.
- **Verdict.** Not worth keeping. It is a trivial instantiation of a known example.

Sources:
- [Tononi 2004, BMC Neuroscience](https://link.springer.com/article/10.1186/1471-2202-5-42)
- [Tononi 2004, PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC543470/)
- [IEEE Spectrum: "A bit of theory"](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
- [arXiv 1807.02103: Making Sense of Consciousness as Integrated Information](https://arxiv.org/pdf/1807.02103)
- [Scientific American: Tononi excerpt](https://www.scientificamerican.com/article/what-is-fundamental-nature-consciousness-giulio-tononi-excerpt/)
- [IEP: Integrated Information Theory](https://iep.utm.edu/integrated-information-theory-of-consciousness/)
- [Cerullo, PLOS Comp Bio (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
