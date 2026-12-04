# A self-copying bit cannot be a zombie: under IIT it has at least one bit of experience, and every copy of it has the same quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [096-a-self-copying-bit-cannot-be-a-zombie-under-iit-it-has-at-le-try1.lean](096-a-self-copying-bit-cannot-be-a-zombie-under-iit-it-has-at-le-try1.lean)

## Result
Take any world, and any system in it that is a single binary element which copies its own state forward and is currently ON (`selfSys`). Under the hypothesis, that system:

1. has experience,
2. has a quantity of experience of at least `log 2`, which is one bit measured in nats, and
3. has exactly the same experiential quality as every other system in that world that is also a self-copying bit in the ON state.

So a one-bit memory cell, a physically trivial device, cannot lack experience. It is guaranteed a nonzero amount of experience, and every copy of it experiences the same thing.

## How it follows from the hypothesis
1. **Φ is at least log 2 for the self-loop.** The only admissible cut on one element severs its self-loop and replaces its input with uniform noise. The intact cause repertoire puts probability 1 on the actual state, and the cut one puts 1/2 on it. The effect repertoires are the same. So both losses are at least `1 · log(1/(1/2)) = log 2`, and this gives `bigPhi_self`.
2. **Φ is therefore strictly positive** (`selfLoop_phi_pos`). This means system `i` passes the hypothesis's condition `0 < bigPhi`.
3. **The hypothesis then gives three facts:** `conscious i`, `quantity i = bigPhi (sys i)`, and quality invariance under causal isomorphism.
4. **Quantity bound.** Rewrite the quantity as Φ and apply step 1. This gives `log 2 ≤ quantity i`.
5. **Shared quality.** Any `j` with `sys j = selfSys` is causally isomorphic to `i` through the identity relabelling (`selfIso`). So the invariance clause forces `quality j = quality i`.

## Why the hypothesis is needed
The phenomenal fields of a `World` are free. The world `wNo` contains only self-copying bits, yet none of them has experience. Condition 1 of the Result fails at system 0, so the Result cannot hold without the hypothesis. The physical computation (Φ ≥ log 2) and the phenomenal conclusion are only connected through the hypothesis.

```lean
/-- In every world, each self-copying ON bit has experience, at least one bit
(log 2 nats) of it, and all such bits share one experiential quality. -/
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
- **MATCH.** The body of the English text matches Result clause for clause. It covers experience, quantity ≥ log 2 nats (one bit), and shared quality among systems equal to `selfSys`. The headline says "a self-copying bit" and leaves out "currently ON". The body does restrict to the ON state, so this is a small looseness, not an overclaim. The line "every copy experiences the same thing" only covers systems that are literally `selfSys` in the same world. It does not cover copies up to relabelling in general, but in the n=1 case those are the same thing.
- **FROM_WILD: NO.** Result is a special case of the Hypothesis, specialised to `i` with `sys i = selfSys`.
  - The only new content is a computation in the modelling layer: Φ(selfSys) ≥ log 2. That is a fact about the chosen definitions, not about consciousness.
  - The quality clause uses the hypothesis's isomorphism-invariance only through the identity isomorphism, so it is decorative. Any j with `sys j = sys i` is trivially "isomorphic".
  - `wNo` shows the hypothesis is needed, but only in the sense that any free phenomenal field needs some bridge axiom. It does not show the wild part of the hypothesis does real work.
  - The Φ>0 result also depends on an ad hoc modelling choice. For n=1 the code allows a "cut" that severs the self-loop (`Mᶜ.Nonempty ∨ n = 1`, and the targets fall back to M). That convention, not IIT, creates the nonzero Φ. Under a strict bipartition-only definition a single element has no admissible cut and Φ = 0. So the headline "a one-bit memory cell cannot be a zombie" partly comes from how the cut was defined.
- **NOVELTY: KNOWN.** That a trivial one-bit device has minimal, nonzero consciousness (about 1 bit) under IIT is a standard example. It goes back to Tononi 2004, the photodiode, and is repeated throughout the literature as both an illustration and a reductio. The self-loop version adds nothing new physically or philosophically.
- **Searches:** "Tononi photodiode integrated information 1 bit minimally conscious".
- **Verdict:** Not worth keeping. It is a renamed version of the textbook photodiode example plus a definitional computation.

Sources:
- [Tononi 2004, BMC Neuroscience (PMC543470)](https://pmc.ncbi.nlm.nih.gov/articles/PMC543470/)
- [Tononi 2008, Biol. Bull. (PMC2386970)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2386970)
- [IEEE Spectrum, "A Bit of Theory"](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
- [arXiv 1807.02103, review of IIT](https://arxiv.org/pdf/1807.02103)
- [Scientific American, Tononi excerpt](https://www.scientificamerican.com/article/what-is-fundamental-nature-consciousness-giulio-tononi-excerpt/)
- [Cerullo 2015 critique (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
