# A self-copying bit has experience of exactly ln 2, and all its copies have the same quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [096-a-self-copying-bit-has-experience-of-exactly-ln-2-and-all-it-try1.lean](096-a-self-copying-bit-has-experience-of-exactly-ln-2-and-all-it-try1.lean)

## Result
Take any world in which IIT holds. Every system in it that is a single binary element copying its own state, and currently ON, has these properties:
1. It has experience.
2. The quantity of that experience is exactly ln 2 (one bit, measured in nats).
3. Every other copy of that system in the world has exactly the same quality of experience.

So IIT gives an exact number for the experience of the simplest possible self-referential circuit. That number is the same in every world where the hypothesis holds. All such circuits also share one point in quality space.

## How it follows from the hypothesis
1. Every state of a one-element system is either ON (`slState`) or OFF (`st1_cases`).
2. With the element ON, the intact cause and effect repertoires give probability 1 to ON (`C1`, `E1`) and 0 to OFF (`C1off`, `E1off`). The cut repertoires give 1/2 to ON (`C2`, `E2`).
3. If a repertoire pair has that shape, the intrinsic difference is exactly ln 2 (`idiff_eq_log2`):
   - The ON state contributes 1 · log(1/(1/2)) = ln 2.
   - The OFF state contributes 0 · log(...) = 0, which is at most ln 2.
   - So the supremum is ln 2, with the lower bound coming from `idiff_ge`.
4. The only admissible cut is M = {0}, so Φ is at most the cause loss, which is ln 2 (`bigPhi_le`). The given lower bound `bigPhi_self` then makes Φ exactly ln 2 (`bigPhi_eq`).
5. Φ > 0, so the hypothesis applies. It says the system is conscious and that its quantity equals Φ, which is ln 2.
6. Any two such copies are causally isomorphic through the identity relabelling. So the hypothesis's quality clause makes their qualities equal.

## Why the hypothesis is needed
The phenomenal fields of a world are free. In `wNo` every system is the self-copying bit, yet none has experience. So the Result fails there. Only the hypothesis ties experience, quantity and quality to the causal structure.

```lean
/-- IIT's prediction for a self-copying binary element in the ON state: it has
experience, the quantity is exactly ln 2, and every copy of it has the same quality. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, w.sys i = selfSys →
    w.conscious i ∧ w.quantity i = Real.log 2 ∧
    (∀ j : ℕ, w.sys j = selfSys → w.quality j = w.quality i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches `Result`. Every system equal to `selfSys` (one element that copies itself, currently ON) is conscious and has quantity exactly ln 2, and all copies of it share one quality. Two small points. The phrase "same in every world where the hypothesis holds" is just the universal quantifier, so it adds nothing. "One bit, measured in nats" is accurate only because this file uses the natural log. IIT 4.0 uses log₂, and there the number is 1 bit.
- **FROM_WILD: NO. This is an instantiation of the hypothesis.** `Hypothesis` already says that any system with Φ > 0 is conscious, has quantity Φ, and has a quality that is the same across causally isomorphic copies. `Result` applies that to one hand-built system. The only work beyond the hypothesis is evaluating the file's own simplified Φ on a one-element self-loop, which comes out to ln 2. That is ordinary arithmetic inside the modelling choices: ln(1/(1/2)), with a single admissible cut. The quality clause is even weaker, because sys j = sys i, so the identity relabelling gives the isomorphism. The wild part, that experience *is* Φ, enters only as a premise to plug into. Nothing nontrivial comes out of it. The value ln 2 is also an artefact of this file's simplified system-level Φ: min of cause and effect loss, the max-type intrinsic difference, a uniform prior, natural log. It is not a prediction that IIT itself commits to.
- **NOVELTY: KNOWN.** Worked examples in the IIT literature routinely compute φ for tiny systems of COPY or self-loop units, and get one unit of value, i.e. 1 ibit. My search found no source that does exactly a lone self-loop unit. The closest is a dyad paper applying IIT 4.0, which gets φ = 1 for each unit in its current state and notes that a self-connection is what gives a unit nonzero effect information. The claim that "simple circuits are slightly conscious" is already the textbook statement of IIT's panpsychist consequence.

Sources:
- [IIT 4.0 (Albantakis et al., 2023), arXiv](https://arxiv.org/pdf/2212.14787)
- [IIT 4.0, PMC](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
- [IIT 4.0, PubMed](https://www.pubmed.gov/37847724/)
- [IIT 4.0, PhilPapers](https://www.philpapers.org/rec/ALBIIT)
- [Quantum Superpositions of Conscious States in a Minimal Integrated Information Model (dyad example)](https://arxiv.org/pdf/2309.13826)
- [Integrated Information in the Active Inference Framework](https://arxiv.org/pdf/2608.14165)

**Verdict:** not worth keeping. It is a decorative special case of the hypothesis evaluated on a toy Φ.
