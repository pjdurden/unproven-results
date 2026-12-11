# Under IIT, a one-bit self-copying memory has experience of at least log 2, shared by all its relabelled copies

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [096-under-iit-a-one-bit-self-copying-memory-has-experience-of-at-try1.lean](096-under-iit-a-one-bit-self-copying-memory-has-experience-of-at-try1.lean)

## Result
Take any world that satisfies the hypothesis. Suppose one of its systems is a single binary element that copies its own state forward in time and is currently ON. That is a one-bit memory cell. Then that system:
1. has experience;
2. has an amount of experience of at least log 2, which is one bit expressed in natural-log units;
3. has an experience whose quality is shared by every system in the world that is causally isomorphic to the one-bit memory, so the quality is the same in any copy, whatever its labelling.

So the hypothesis forces experience onto the simplest possible memory element. It also gives a nonzero lower bound on how much experience it has, and makes the quality of that experience the same in every copy. The one-bit memory is a plain feedback circuit, and none of this follows from the physics alone.

## How it follows from the hypothesis
1. Compute Φ for the one-bit memory. The only admissible cut is M = {0}, and it severs the self-loop. The cut mechanism replaces the input with uniform noise, so the cut element is ON with probability 1/2 (`cut_sl`).
2. The intact cause and effect repertoires give the actual state probability 1. The cut ones give it 1/2 (`C1`, `C2`, `E1`, `E2`).
3. The intrinsic difference is a supremum, and it is at least its value at the actual state: 1 · log(1/(1/2)) = log 2 (`idiff_ge`). So both the cause loss and the effect loss are at least log 2, and therefore so is their minimum, phiCut (`phiCut_self`).
4. Φ is the infimum over the single admissible cut, so Φ ≥ log 2 > 0 (`bigPhi_self`, `selfLoop_phi_pos`).
5. Because Φ > 0, the hypothesis applies to that system. It gives experience, quantity equal to Φ (so quantity ≥ log 2 by step 4), and a quality that is the same in every causally isomorphic system. Rewriting with `w.sys i = selfSys` turns isomorphism to `selfSys` into isomorphism to system `i`.

## Why the hypothesis is needed
The phenomenal fields of a world are free. The world `wNo` fills every slot with the one-bit memory, which has Φ ≥ log 2, but says that no system has experience. The physics is identical in both cases, and the Result fails in `wNo` at system 0. So the experience of the memory bit, and its lower bound, come entirely from the hypothesis that experience is integrated information.

```lean
/-- IIT consequence for the one-bit self-copying memory: wherever it occurs in a world,
it has experience, at least log 2 of it, and a quality shared by all its relabelled copies. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, w.sys i = selfSys →
    w.conscious i ∧
    Real.log 2 ≤ w.quantity i ∧
    (∀ j : ℕ, CausalIso selfSys (w.sys j) → w.quality j = w.quality i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says the same thing as `Result`: a single self-copying bit that is currently ON has experience, its quantity is at least log 2, and every causally isomorphic copy has the same quality. One caveat: the title says "Under IIT", but Φ here is a simplified toy measure. It uses one system-level directed cut and a max-based intrinsic difference. It is not the full IIT 4.0 computation, which would need a full search for the minimum-information partition, plus the complex and Φ-structure. The "log 2" bound depends on that simplified measure. The body of the write-up is open about this, so I'm not treating it as a mismatch.
- **FROM_WILD is NO.** `Result` is a direct special case of `Hypothesis`. Instantiate it at `i`, rewrite `w.sys i = selfSys`, and replace `quantity = Φ` with the computed bound `Φ ≥ log 2`. The only non-trivial work is evaluating the modeller's own Φ definition on a one-element system, which is ordinary arithmetic (log(1/(1/2)) = log 2). The wild content ("Φ>0 ⇒ experience, quantity = Φ, quality fixed by causal structure") is assumed and then restated. Nothing new is derived from it. The `wNo` argument only shows that the phenomenal fields are free variables, which is true by construction. It doesn't show any non-trivial use of the hypothesis. This is the "instantiated / special case" situation, so the answer is NO.
- **NOVELTY: KNOWN.** It is a well-known consequence, and a standard criticism, that IIT gives nonzero consciousness to trivial feedback systems. Tononi's 2004 "photodiode" example is minimally conscious, and Aaronson made his "expander graph / simple circuits are conscious" objection in 2014. IIT 4.0 explicitly applies to any system of units, and related work treats minimal 1–2-unit systems as each specifying irreducible distinctions. I found no source that computes a 1-unit self-loop specifically, but the qualitative conclusion is textbook IIT. The specific number "log 2" only comes from the authors' toy measure.
- **Verdict.** Not worth keeping. It is a tautological instantiation of the hypothesis plus a toy calculation.

Sources:
- [IIT 4.0 (Albantakis et al. 2023), PMC](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
- [IIT 4.0 arXiv](https://arxiv.org/pdf/2212.14787)
- [IIT 4.0 PhilPapers](https://www.philpapers.org/rec/ALBIIT)
- [PubMed 37847724](https://www.pubmed.gov/37847724/)
- [Quantum superpositions in a minimal IIT model (dyad analysis)](https://arxiv.org/pdf/2309.13826)
- [Integrated Information in the Active Inference Framework](https://arxiv.org/pdf/2608.14165)
- [arXiv 2506.13825](https://arxiv.org/html/2506.13825v1)
- [Papers with Code IIT 4.0](https://paperswithcode.com/paper/integrated-information-theory-iit-4-0)
- [docs.rs exo-core (non-authoritative)](https://docs.rs/exo-core/0.1.1/src/exo_core/consciousness.rs.html)
- [Adversarial test, PubMed 40307561](https://pubmed.ncbi.nlm.nih.gov/40307561/)
- [Integrated information theory (Wikipedia)](https://en.wikipedia.org/wiki/Integrated_information_theory)
