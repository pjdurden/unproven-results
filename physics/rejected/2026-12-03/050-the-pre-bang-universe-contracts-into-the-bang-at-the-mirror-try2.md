# The pre-Bang universe contracts into the Bang at the mirror rate, and the Bang is the only zero-size moment

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [050-the-pre-bang-universe-contracts-into-the-bang-at-the-mirror-try2.lean](050-the-pre-bang-universe-contracts-into-the-bang-at-the-mirror-try2.lean)

## Result
Take any World where the hypothesis holds.

1. **Only one singularity.** The physical size of the universe, |a(τ)|, is zero only at the Bang (τ = 0). The pre-Bang branch never reaches zero size at any earlier time. It also does not sit at zero size as an empty, static phase.
2. **Mirror contraction.** Suppose the scale factor has derivative H at some conformal time τ > 0 after the Bang. Then at the mirrored time -τ, the physical size |a| equals a(τ) and changes at rate exactly -H. So every expanding epoch after the Bang has a matching contracting epoch before it. The universe before the Bang collapses into the Bang at the same rate ours expands out of it. In particular, the conformal Hubble rate |a|'/|a| at -τ is exactly the negative of a'/a at τ.

## How it follows from the hypothesis
1. **The scale factor is negative before the Bang.** For t < 0, oddness gives a(t) = -a(-t). Since -t > 0, a(-t) > 0, so a(t) < 0. After the Bang, a(t) > 0 by `a_pos`. So |a(t)| = 0 forces t = 0. Conversely, |a(0)| = 0 by `a_bang`.
2. **The derivative of a is even.** Assume a has derivative H at τ. The chain rule shows that t ↦ -a(-t) has derivative -(H·(-1)) = H at -τ. By oddness, that function is a itself. So a also has derivative H at -τ.
3. **|a| equals -a near -τ.** a(-τ) = -a(τ) < 0, and a is continuous at -τ because it is differentiable there. So a stays negative on a neighbourhood of -τ, and on that neighbourhood |a| = -a.
4. **Derivative of the physical size.** -a has derivative -H at -τ. Because |a| agrees with -a near -τ, |a| also has derivative -H there.
5. **Equal size.** |a(-τ)| = |-a(τ)| = a(τ), using a(τ) > 0.

## Why the hypothesis is needed
Take the World `wHalf`, where a(τ) = max(τ, 0). It satisfies every World axiom: a(0) = 0 and a > 0 after the Bang. But it describes a universe that sat at zero size forever before the Bang. Here |a(-1)| = 0 with -1 ≠ 0, so the "only one singularity" part of the Result fails. In the same world |a| is constant near -1, so the mirror-contraction part fails too. Only the odd-scale-factor part of the CPT mirror (the reflection of the geometry through the Bang) rules this out.

```lean
/-- The Bang is the only moment of zero physical size, and every expansion rate H at
conformal time τ > 0 is mirrored by contraction of the physical size |a| at rate -H at
time -τ, with the same size there. -/
def Result (w : World) : Prop :=
  (∀ t : ℝ, |w.a t| = 0 ↔ t = 0) ∧
  (∀ τ H : ℝ, 0 < τ → HasDerivAt w.a H τ →
    HasDerivAt (fun t => |w.a t|) (-H) (-τ) ∧ |w.a (-τ)| = w.a τ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Most of the English follows the Lean statement: |a| is zero only at τ=0, |a(−τ)| = a(τ), and |a| has derivative −H at −τ when a has derivative H at τ. The trouble is the physical reading. Phrases like "the pre-Bang universe collapses into the Bang at the same rate ours expands", "every expanding epoch has a matching contracting epoch" and "does not sit at zero size as an empty, static phase" add meaning the formal Result does not have. The Result only describes |a| as a function of the coordinate τ. The hypothesis's own third conjunct (entropy symmetric about τ=0, so time's arrow points backward before the Bang) says the pre-Bang branch is a time-reversed image. Seen from inside that branch, it expands away from the Bang. BFT describe it the same way: an antimatter universe running backward in time, not a collapsing phase. So "contracts into the Bang" is a coordinate artifact presented as physics, and it contradicts the hypothesis being formalized. The Hubble-rate sentence (|a|'/|a| at −τ = −a'/a at τ) does follow, but the English as a whole claims more than the Result.
- **FROM_WILD.** The Result uses only the first conjunct, that a is odd. The C part (antiparticle densities) and the entropy/time-arrow part are never used. Even the first conjunct does no physics work. From "a is odd and a > 0 for τ > 0" the rest is first-year calculus: |a| is even and positive away from 0, and an even function has an odd derivative. That is a restatement of a modelling input, not a consequence of the CPT-mirror idea. Nothing about antimatter, CPT or neutrinos is involved. The `wHalf` counterexample only shows that oddness is not a World axiom. It does not show that anything interesting depends on the wild hypothesis.
- **NOVELTY.** Boyle, Finn and Turok state this directly in the source paper: their Eq. (1) "implies that the scale factor is odd, a(−τ) = −a(τ), with a ∝ τ near the bang". They also say the bang is a topologically enforced singularity, so bounces with a_min > 0 are disfavored. That is the "only one singularity" half of the Result. Boyle and Turok's later two-sheeted paper describes the a < 0 sheet explicitly. I ran one search ("Boyle Finn Turok CPT-symmetric universe scale factor odd function of conformal time"); the quotes above are from its result summary, and I didn't open the papers to check the wording or equation numbers.
- **Verdict:** discard. The Result follows trivially from the input, the English overstates it with a misleading "contracting" reading, and the content is already in the source paper.

Sources:
- [Boyle, Finn, Turok ,  CPT-symmetric Universe (arXiv:1803.08930)](https://arxiv.org/pdf/1803.08930v1)
- [Boyle, Turok ,  Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204)
- [Volovik ,  Comment to the CPT-symmetric Universe (arXiv:1902.07584)](https://arxiv.org/pdf/1902.07584)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
