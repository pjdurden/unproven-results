# Hartmanis-Stearns implies that the series ∑ 2^-(k(k+3)/2+1) is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [091-hartmanis-stearns-implies-that-the-series-2-k-k-3-2-1-is-tra-try1.lean](091-hartmanis-stearns-implies-that-the-series-2-k-k-3-2-1-is-tra-try1.lean)

## Result
The real number

  ξ = ∑_{k≥0} 2^{-(k(k+3)/2 + 1)} = 0.1010010001000010…₂

is transcendental. Its binary 1s sit at positions k(k+3)/2 = 0, 2, 5, 9, 14, …. Each block of zeros between two consecutive 1s is one longer than the block before it.

## How it follows from the hypothesis
1. **A real-time machine.** The machine has two stacks, each with alphabet `Unit`. Its labels and its internal state are both `Bool`. In label `l` it does one step: it pops stack `l`, pushes one symbol onto stack `!l`, and records in its state whether the pop failed. If the pop failed, it moves to label `!l`. Otherwise it stays in `l`. The output digit is 1 exactly when the pop failed. We describe each configuration by an abstract state (label, height of the current stack, height of the other stack, flag). `step_toCfg` checks that one machine step matches `absNext`, and `toCfg_zero` checks the start configuration.
2. **Rounds.** Suppose a round starts with k+1 symbols on the current stack and none on the other. The machine prints k+1 zeros while it moves them across (`runZeros`). Then it prints a 1, adds one extra symbol and switches stacks (`roundStep`). So right after step `tri k + 1` the state is `(l, k+1, 0, true)` (`absSeq_tri`). Every n can be written as `tri k + j` with j < k+2 (`tri_decomp`). So the printed digit is 1 exactly at the positions `tri k = k(k+3)/2` (`out_eq`).
3. **The number.** Let S = ∑ dig(n)/2^(n+1). By steps 1 and 2, its base-2 digits are computed in real time. We have 0 ≤ S < 1 because the digit at position 1 is 0, so `Int.fract S = S`. Together this gives `RealTimeComputableReal 2 S`.
4. **S is irrational** (`not_rat`). Suppose S = a/b. Let N = tri b + 1. The tail of the series after position N equals 2^{-N}·U, where U = ∑ dig(i+N)/2^(i+1). The first b+1 digits of U are 0 and the next one is 1, so 0 < U ≤ 2^{-(b+1)}. Also, 2^N·S equals an integer (`Apart`) plus U. Multiplying by b shows that b·U is an integer. But b < 2^(b+1), so b·U lies strictly between 0 and 1, which is impossible.
5. **Conclusion.** The hypothesis says S is rational or transcendental, and step 4 rules out rational. `Function.Injective.hasSum_iff` rewrites the sum over positions as the sum over k, so S = ξ.

## Why the hypothesis is needed
For series like this one, the transcendence tools available in Mathlib come from Liouville's criterion. That criterion needs the gaps between exponents to grow very fast. Here the exponents grow only quadratically, so cutting off the series gives rational approximations that are far too weak for Liouville. Up to an algebraic change of variable, ξ is the value of a Jacobi theta series at an algebraic point. The known unconditional proof that such values are transcendental goes through Nesterenko's theorem on the algebraic independence of values of modular functions, and Mathlib does not have that theorem. In the proof below, transcendence comes only from the hypothesis. Real-time computability and irrationality are proved directly.

```lean
def Result : Prop :=
  Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ (k * (k + 3) / 2 + 1))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says Hypothesis implies that ξ = ∑_{k≥0} 2^{-(k(k+3)/2+1)} is transcendental over ℚ. That is exactly what Result says. The digit description 0.1010010001…₂ is also correct.
- **The Result is already a known theorem.** The exponent simplifies: k(k+3)/2 + 1 = (k+1)(k+2)/2, which is the triangular number T_{k+1}. So ξ = ∑_{m≥1} 2^{-m(m+1)/2} = (∑_{m≥0} q^{m(m+1)/2}) − 1 with q = 1/2. The first sum equals ½·q^{-1/8}·θ₂(q^{1/2}), a Jacobi theta value at an algebraic point. Nesterenko (1996) proved that such values are transcendental. Bertrand (1997) and Duverney–Ke. Nishioka–Ku. Nishioka–Shiokawa (1997, "Transcendence of Jacobi's theta series") give the explicit theta-series consequences. So the Result is true unconditionally, and the submission's own "Why the hypothesis is needed" section says as much. The hypothesis is only standing in for a theorem Mathlib doesn't have.
- **The hypothesis is used trivially.** The proof instantiates Hartmanis–Stearns at one number: it builds a two-stack real-time machine, proves the number irrational, and concludes. That is a special case of the conjecture, not a consequence of its wild part. It doesn't tell us anything new about real-time computation or about algebraic numbers. The machine construction and the irrationality proof are routine. Lacunary binary sequences like this one are standard examples of real-time computable sequences.
- **Bottom line.** Not worth keeping as a "consequence of the conjecture." It's a conditional proof of a theorem that has been known since 1996–97. It's only useful as a Mathlib exercise: a real-time TM2 machine plus an irrationality proof.
- **Search caveat.** My one search ("transcendence sum 2^{-n(n+1)/2} triangular numbers theta series Nesterenko Duverney Nishioka") found the Nesterenko and Duverney–Nishioka–Nishioka–Shiokawa theta-series material. It did not find a page that states transcendence of this exact sum. The identification with θ₂ is my own short derivation, but it is standard.

Sources:
- [RIMS Kôkyûroku 1060-10 (theta transcendence)](https://www.kurims.kyoto-u.ac.jp/%7Ekyodo/kokyuroku/contents/pdf/1060-10.pdf)
- [RIMS Kôkyûroku 1319-6](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1319-6.pdf)
- [Transcendence of the Gaussian Liouville number and relatives (arXiv 0806.1694)](https://arxiv.org/pdf/0806.1694)
- [Linear independence of certain numbers in base b (arXiv 2205.15601)](https://arxiv.org/pdf/2205.15601)
- [Hartmanis–Stearns conjecture, Wikipedia](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
