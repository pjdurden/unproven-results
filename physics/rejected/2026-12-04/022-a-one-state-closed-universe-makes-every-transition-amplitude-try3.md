# A one-state closed universe makes every transition amplitude reciprocal

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [022-a-one-state-closed-universe-makes-every-transition-amplitude-try3.lean](022-a-one-state-closed-universe-makes-every-transition-amplitude-try3.lean)

## Result
For every pair of closed-universe preparations a and b, the nonperturbative amplitude is the same in both directions:

G(a,b) = G(b,a).

So the inner product of the full gravitational path integral, wormholes included, is symmetric and not just Hermitian. Hermiticity on its own only gives G(b,a) = conj G(a,b), which lets the two directions differ by a phase. Reciprocity says that phase is zero for every pair. No phase that tells bra from ket (a CP-odd or Berry-type phase) can appear in any overlap of closed-universe states.

## How it follows from the hypothesis
1. Take the two-element family f = (a, b). The path-integral Gram matrix is positive semidefinite, so it is Hermitian. This gives G(b,a) = conj G(a,b) and makes the diagonal entry G(a,a) real.
2. A 2×2 matrix over a field with rank at most 1 has determinant zero. A nonzero determinant would make it invertible, so its rank would be 2.
3. Part (ii), complex rank ≤ 1, applied to (a, b) gives G(a,a)G(b,b) = G(a,b)G(b,a). Take the real part and use step 1: G(a,a)G(b,b) = (Re G(a,b))² + (Im G(a,b))².
4. Part (iii), real rank ≤ 1, applied to (a, b) gives the realified determinant identity G(a,a)G(b,b) = (Re G(a,b))².
5. Subtract step 4 from step 3 to get (Im G(a,b))² = 0. So G(a,b) is real.
6. A real Hermitian entry equals its own conjugate, so G(b,a) = conj G(a,b) = G(a,b).

## Why the hypothesis is needed
Reciprocity does not follow from the structure of a World. Take a world whose nonperturbative space is still one complex dimension, but where preparation 0 and every other preparation differ by the phase i. Then G(0,1) = −i and G(1,0) = i. Positivity holds and the complex rank is 1, but reciprocity fails. What forces every amplitude to be reciprocal is the claim that the one-state space is real (part iii), used together with the rank bound.

```lean
/-- Reciprocity of the nonperturbative closed-universe inner product: the amplitude
  between any two preparations is the same in both directions. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says that for all a and b, G a b = G b a. The English headline and the formula G(a,b) = G(b,a) say the same thing. The line about "no CP-odd or Berry-type phase" just rephrases the same statement, and it lives in a toy model where preparations are labelled by natural numbers. It is not a separate physics claim. I count it as decoration, not overreach, so MATCH is YES.
- **Not from the wild part.** The result is a restatement of part (iii), "the space is real", not a consequence of the striking "only one state" claim:
  - A Hermitian positive semidefinite kernel whose values are all real is symmetric, by definition. Part (iii) is how the hypothesis says "the overlaps are real". Their argument in steps 3–5 just reads Im G = 0 off the two rank conditions, and step 6 is Hermiticity.
  - The real content of HUZ is that the space has only one dimension (part ii). That is used only to get the determinant identity, which is a convenience. The surprising part of the conclusion comes entirely from assuming reality.
  - Their own `notAlways` example shows this. It keeps complex rank 1 and breaks only reality, and reciprocity fails. So reciprocity depends on reality, not on the one-state claim.
  - In HUZ and earlier work, "real" means the overlaps are real numbers. Symmetry of a real Hermitian form is therefore part of what the hypothesis already says, not something derived from it.
  - Verdict: a special case or restatement, plus textbook linear algebra.
- **Novelty.** The abstract of HUZ (arXiv:2501.02359, JHEP 02(2026)108) already says the closed-universe Hilbert space is "one-dimensional and real". For a 1-D space, that is the statement that the overlaps are real, so they are symmetric. I didn't find any paper that states "reciprocity" separately, but the content adds nothing to "real". I'm calling it KNOWN.
- **Searches:** one search, "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real inner product symmetric":
  - [arXiv 2501.02359](https://arxiv.org/abs/2501.02359) ([HTML v2](https://arxiv.org/html/2501.02359v2))
  - [JHEP 02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
  - [arXiv 2503.09681](https://arxiv.org/html/2503.09681v1)
  - [Quanta, Nov 2025](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
- **Recommendation:** don't keep it.
