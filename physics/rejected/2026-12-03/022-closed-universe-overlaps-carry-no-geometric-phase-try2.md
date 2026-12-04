# Closed-universe overlaps carry no geometric phase

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [022-closed-universe-overlaps-carry-no-geometric-phase-try2.lean](022-closed-universe-overlaps-carry-no-geometric-phase-try2.lean)

## Result
Take any three closed-universe preparations a, b, c. Their nonperturbative Bargmann invariant is the product of overlaps around the loop a → b → c → a. It equals the product of their norms:

G(a,b) · G(b,c) · G(c,a) = G(a,a) · G(b,b) · G(c,c).

This loop product is the only phase that cannot be removed by rephasing individual states. Its argument is the Pancharatnam (Berry) geometric phase. So the Result says three things:
- every three-state geometric phase of the closed universe is zero;
- every loop of overlaps is a nonnegative real number;
- every loop is as large as it can be, so the Cauchy-Schwarz bounds around the loop are all equalities.

This holds for every triple, including preparations with different matter content that are perturbatively orthogonal.

## How it follows from the hypothesis
1. A square matrix of size at least 2 with rank at most 1 has determinant zero. If the determinant were nonzero, the matrix would be invertible and its rank would equal its size.
2. Hypothesis (ii) says the 2×2 Gram matrix of any pair (x, y) has rank at most 1. So its determinant is zero: G(x,x)G(y,y) = G(x,y)G(y,x).
3. Every Gram matrix is positive semidefinite, so it is Hermitian: conj G(y,x) = G(x,y).
4. Write T = G(a,b)G(b,c)G(c,a) and P = G(a,a)G(b,b)G(c,c). By step 3, conj T = G(b,a)G(c,b)G(a,c), and P is real.
5. Hypothesis (ii) also gives rank at most 1 for the 3×3 Gram matrix of (a, b, c), so its determinant is zero. Expand this determinant and replace each 2×2 product using step 2. This gives T + conj T = 2P.
6. Multiply T by conj T and regroup the factors into the three pair products of step 2. This gives T · conj T = P².
7. Combine steps 5 and 6: (T − P) · conj(T − P) = T·conj T − P(T + conj T) + P² = 0. Since ℂ has no zero divisors, T = P.

## Why the hypothesis is needed
Steps 5 and 6 both need the Gram matrices of a pair and of a triple to have rank at most 1. So the Result rests on the collapse to one dimension.

Here is a world where the Result fails. Keep the same perturbative structure, but give the nonperturbative inner product rank 2: state 0 maps to (1, 0) and every other state maps to (0, 1). This inner product is positive semidefinite. Around the loop (0, 1, 1), the overlap product is 0 but the product of norms is 1.

Positivity and Hermiticity alone only give |T| ≤ P. The proof never uses the reality clause (iii). The Result comes from one-dimensionality alone.

```lean
/-- Vanishing geometric phase: around any loop of three prepared closed-universe
  states, the product of nonperturbative overlaps (the Bargmann invariant) equals
  the product of their norms. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English section headed "Result" says what the Lean `Result` says: G(a,b)G(b,c)G(c,a) = G(a,a)G(b,b)G(c,c) for all a, b, c. It is also right that the proof uses (ii) and PSD/Hermiticity and never uses the reality clause (iii). The counterexample checks out: on loop (0,1,1) with feature vectors (1,0) and (0,1), the overlap product is 0 and the norm product is 1. There is one small overstatement in the framing. The three-point loop is not "the only phase that cannot be removed by rephasing": longer Bargmann loops are also rephasing-invariant, though they reduce to three-point ones in the generic case. Also, when T = P = 0 the phase is undefined rather than zero. Neither point changes the formal content, so I'm calling it YES.
- **From wild: NO.** The Result is a restatement of the rank ≤ 1 clause, not a consequence that goes beyond it.
  - **Forward direction.** A PSD kernel whose Gram matrices all have rank ≤ 1 is G(a,b) = v_a·conj(v_b) for one complex number per state. Then the loop product is |v_a|²|v_b|²|v_c|² right away. This is just the textbook fact that a one-dimensional Hilbert space has no geometric phase, because every Bargmann invariant is trivial.
  - **Converse.** Given PSD, the Result implies rank ≤ 1. Take the triple (a,b,b): if G(b,b) ≠ 0, you get |G(a,b)|² = G(a,a)G(b,b). That is Cauchy–Schwarz with equality, so every state is collinear with b. If G(b,b) = 0, then b is a null state.
  - **So:** under the modelling assumption G_psd, Result ⇔ Hypothesis (ii), up to the nonzero clause (i). The 7-step determinant-expansion proof takes the long way to a one-line fact. It is "known mathematics plus a restatement", and there is no new physics. The reality clause, which is the distinctive "and real" part of the HUZ claim, is not used at all.
- **Novelty: NOT FOUND.** I ran one search: "closed universe one-dimensional Hilbert space Bargmann invariant geometric phase Harlow Usatyuk Zhao". It found the HUZ paper and related closed-universe work, and one general paper on Bargmann invariants with no gravity content. No source links Bargmann invariants or geometric phase to the one-state closed universe. It is not stated in the literature only because it is trivial, so its absence doesn't make it novel. Verdict: not worth keeping.

Sources:
- [arXiv:2501.02359 (HUZ)](https://arxiv.org/pdf/2501.02359)
- [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [alphaxiv overview](https://alphaxiv.org/overview/2501.02359v2)
- [Quanta article](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
- [SciPost Usatyuk–Wang–Zhao](https://scipost.org/submissions/scipost_202406_00057v1)
- [JHEP10(2025)166](https://link.springer.com/10.1007/JHEP10(2025)166)
- [quant-ph/9907080 Bargmann invariants & geometric phases](https://arxiv.org/pdf/quant-ph/9907080)
