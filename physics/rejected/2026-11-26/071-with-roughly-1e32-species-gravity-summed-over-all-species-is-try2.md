# With roughly 1e32 species, gravity summed over all species is as strong at the Z mass as a small electroweak loop effect

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [071-with-roughly-1e32-species-gravity-summed-over-all-species-is-try2.lean](071-with-roughly-1e32-species-gravity-summed-over-all-species-is-try2.lean)

## Result
Take the Z boson mass, m_Z = 91.19 GeV. With N species, gravity at the Z mass has total strength N·(m_Z/M_P)^2 when it is summed over all species. The species bound makes this equal to (m_Z/Λ)^2. The Result says this number lies strictly between 5×10^-4 and 6×10^-2.

A single species couples to gravity at the Z mass with strength (m_Z/M_P)^2, which is about 6×10^-35. Under the hypothesis, the summed strength is about 32 orders of magnitude larger. That puts it in the same range as electroweak radiative corrections, of order α/4π to α. The Z-pole measurements at LEP reached precision at the 10^-3 to 10^-4 level, so gravity would no longer be negligible in that precision physics.

## How it follows from the hypothesis
1. The species bound gives Λ^2 · N = M_P^2, with M_P = 1.22×10^19 GeV. Because N > 0, this can be solved as Λ^2 = M_P^2 / N.
2. Substituting gives (m_Z/Λ)^2 = m_Z^2 / Λ^2 = m_Z^2 · N / M_P^2. The summed coupling is linear in N.
3. Lower bound: N ≥ 10^31 gives m_Z^2 · N / M_P^2 ≥ 8315.6×10^31 / 1.4884×10^38, which is about 5.59×10^-4. That is greater than 5×10^-4.
4. Upper bound: N ≤ 10^33 gives at most about 5.59×10^-2. That is less than 6×10^-2.
5. In Lean, each bound is a linear inequality in N once the denominator is cleared, and `nlinarith` closes it from the matching half of the hypothesis.

## Why the hypothesis is needed
Take a world with a single species (N = 1). Then Λ = M_P, and the summed coupling at the Z mass is (91.19 / 1.22×10^19)^2, about 5.6×10^-35. That is far below 5×10^-4, so the Result fails. The species bound alone does not make gravity matter at the Z pole. Only the huge number of species does.

```lean
/-- Z boson mass in GeV. -/
def mZ : ℝ := 9119 / 100

/-- Gravitational coupling at the Z mass, summed over all species: (m_Z / Λ)^2 = N (m_Z / M_P)^2. -/
def zCoupling (w : World) : ℝ := (mZ / w.cutoff) ^ 2

def Result (w : World) : Prop :=
  5 / (10 : ℝ) ^ 4 < zCoupling w ∧ zCoupling w < 6 / (10 : ℝ) ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result says only that 5e-4 < (m_Z/Λ)² < 6e-2, with m_Z = 91.19 GeV. The English writeup states this correctly, then goes further. Its headline says gravity is "as strong at the Z mass as a small electroweak loop effect", and the body adds "same range as electroweak radiative corrections", the LEP precision of 1e-3 to 1e-4, and "gravity would no longer be negligible in that precision physics". None of that is in the Result. Calling a dimensionless ratio a "coupling summed over all species" also treats N copies of a tree-level quantity as one physical observable. Nothing in the Lean code supports that reading, and it ignores the question of whether species-summed effects even reach SM observables at the Z pole. The English claims more than the Result, so the answer is NO.
- **FROM_WILD.** The Result is the hypothesis in different units. The species bound gives (m_Z/Λ)² = N·(m_Z/M_P)², and m_Z/M_P is a fixed constant. So the condition 1e31 ≤ N ≤ 1e33 maps one-to-one onto Λ lying between about 0.39 and 3.9 TeV. In this model the Result is equivalent to that range: the claimed interval is just the image of [1e31, 1e33] under a fixed linear map, with the endpoints rounded outward. "Λ is near 1 TeV" is already stated in the hypothesis itself ("puts Λ near 1 TeV"). The proof is two linear `nlinarith` steps, and the N=1 counterexample only shows that the number does depend on N. This is a restatement, so the hypothesis is used only in a trivial way.
- **NOVELTY.** Dvali and Redi, and later Dvali's papers, state the central facts directly: the cutoff is M_P/√N, gravity at energy E becomes N·E²/M_P² strong and reaches strong coupling at Λ, and N ~ 1e32 gives TeV gravity. Comparing a ~TeV gravity cutoff with electroweak-scale physics is the reason the 10^32-species proposal exists. My search found no paper that phrases it as "gravitational strength at the Z pole compared with LEP precision". It is still a one-line corollary of known results with nothing new in it.
- **Verdict:** Not worth keeping. It renames the hypothesis rather than deriving anything new from it.

Searches: "Dvali species bound N E^2/M_P^2 gravitational coupling enhanced by number of species TeV electroweak precision"

Sources:
- [arXiv:0710.4344 (Dvali–Redi)](https://web3.arxiv.org/abs/0710.4344)
- [arXiv:0806.3801 (Nature of microscopic black holes and gravity in theories with particle species)](https://ar5iv.labs.arxiv.org/html/0806.3801)
- [arXiv:0804.0769 (Gravity cutoff in theories with large numbers of species)](https://ar5iv.labs.arxiv.org/html/0804.0769)
- [arXiv:0912.3167](https://web3.arxiv.org/pdf/0912.3167)
- [Black hole bound on the number of species (typeset.io)](https://typeset.io/pdf/black-hole-bound-on-the-number-of-species-and-quantum-1pieylo3kv.pdf)
