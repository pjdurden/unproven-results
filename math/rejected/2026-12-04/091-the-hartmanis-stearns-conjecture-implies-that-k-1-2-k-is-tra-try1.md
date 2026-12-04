# The Hartmanis–Stearns conjecture implies that ∑_{k≥1} 2^(−k²) is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [091-the-hartmanis-stearns-conjecture-implies-that-k-1-2-k-is-tra-try1.lean](091-the-hartmanis-stearns-conjecture-implies-that-k-1-2-k-is-tra-try1.lean)

## Result

The real number ξ = ∑_{k≥1} 2^(−k²) is transcendental. In binary it is 0.1101000010000001…, with a digit 1 exactly at the perfect-square positions 1, 4, 9, 16, ….

## How it follows from the hypothesis

1. **A real-time machine for the digits.** Binary digit n of ξ (counting from 0) is 1 exactly when n+1 is a perfect square. A two-stack `TM2` machine prints these digits one per step:
   - Both stacks use a one-letter alphabet. One of them is the "source".
   - If the source is nonempty, the machine moves one symbol from the source to the other stack and prints 0.
   - If the source is empty, it pushes two symbols onto the other stack, swaps which stack is the source, and prints 1.
   - So the runs of 0s between consecutive 1s have lengths 0, 2, 4, 6, …. The 1s fall on steps k²+2k, which are the positions where n+1 is a square.
   - In Lean: `hs_step` shows that one machine step matches an abstract counter update `hsAbs`. `hs_phase` and `hs_start` give the exact state at time j²+i. `hs_dig_one` and `hs_dig_zero` turn this into the digit rule. `hs_dig_rt` packages the machine as `RealTimeComputableSeq 2 hsDig`.
2. **The digits add up to ξ.** The map k ↦ k²+2k is injective, and every digit outside its range is 0. Reindexing the series gives `HasSum hsTerm ξ` (`hs_term_hasSum`). Also 0 ≤ ξ < 1, so `Int.fract ξ = ξ`. The strict bound comes from comparing ξ with the geometric series ∑ 2^(−k−1) = 1. Hence ξ is real-time computable in base 2.
3. **Apply the hypothesis.** The hypothesis says ξ is rational or transcendental.
4. **ξ is irrational** (`hs_xi_irrational`). Suppose ξ = p/D, and split off the tail τ = ξ − ∑_{k<D} 2^(−(k+1)²).
   - The number 2^(D²)·∑_{k<D} 2^(−(k+1)²) is a natural number A.
   - So Z = 2^(D²)·p − D·A is an integer, and Z = D·2^(D²)·τ.
   - The tail is positive because it is a series of positive terms, so it is larger than the zero series.
   - Comparing the tail with a geometric series gives 2^(D²)·τ ≤ 2^(−D).
   - Since D < 2^D, this gives 0 < Z < 1, which is impossible for an integer.
5. So ξ is transcendental.

## Why the hypothesis is needed

Mathlib can show that ξ is irrational (step 4) and that it is real-time computable (steps 1 and 2). What it cannot do is get from irrational to transcendental for this number.

ξ is not a Liouville number. Its rational approximations have error only about q^(−1−2/√(log₂ q)), which is far too weak for Liouville's criterion. Liouville's criterion is the only transcendence tool Mathlib has for series like this one.

Without the hypothesis, the transcendence of this theta-type value is known only through deep work on theta functions and modular forms building on Nesterenko's theorem, and none of that is in Mathlib. In this proof the hypothesis does that job: once a real-time machine prints ξ and ξ is irrational, ξ must be transcendental.

```lean
/-- The real number `∑_{k ≥ 1} 2^(-k^2)`, written as a sum over `k ≥ 0` of `2^(-(k+1)^2)`.
Its binary expansion has a `1` exactly at the perfect-square positions. -/
def xi : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ ((k + 1) ^ 2)

/-- `∑_{k ≥ 1} 2^(-k^2)` is transcendental over `ℚ`. -/
def Result : Prop := Transcendental ℚ xi
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean `Result` says that ξ = ∑_{k≥0} 2^{-(k+1)²} = ∑_{k≥1} 2^{-k²} is transcendental over ℚ. The English claim says the same and nothing more. The extra prose (irrationality, the real-time machine, "not Liouville") describes how the proof works; it adds nothing to the claim.
- **From wild: NO.** `Result` is a known theorem that does not depend on the conjecture. Nesterenko (1996) applies here, and Bertrand and Duverney–Ke. Nishioka–Ku. Nishioka–Shiokawa (Proc. Japan Acad. 72A (1996), "Transcendence of Jacobi's theta series") show that ∑ α^{n²} is transcendental for every algebraic 0 < |α| < 1. Taking α = 1/2 gives exactly ξ. The writeup admits this itself ("known only through deep work … building on Nesterenko's theorem").
  - The hypothesis is only used by plugging in one number: b = 2 and x = ξ. The two facts that make that possible are routine. The squares sequence is real-time computable, which is classical (Fischer–Meyer–Rosenberg), and ξ is irrational, which is elementary.
  - So the "wild" part (that algebraic irrationals cannot be printed in real time) proves nothing that wasn't already known. It just stands in for a theorem Mathlib doesn't have. That makes it a special case of the conjecture plus formalisation glue, not a new consequence.
  - Worse, the dependence runs the other way. Known transcendence results like this one are the standard evidence *for* Hartmanis–Stearns: they confirm that particular real-time numbers are transcendental.
- **Novelty: KNOWN.** The result is a standard corollary of Nesterenko's theorem (1996). The Mathlib gap is not a mathematical contribution.
- **Search:** "transcendence of sum 2^{-n^2} theta Nesterenko Duverney Nishioka Shiokawa". The search turned up the Proc. Japan Acad. note and later papers that cite the transcendence of ∑ α^{n²} for algebraic α. I didn't see the full text of the 1996 paper's theorem statement; the attribution comes from the later papers.

Sources:
- [Duverney–Nishioka–Nishioka–Shiokawa, Proc. Japan Acad. (projecteuclid)](https://projecteuclid.org/download/pdf_1/euclid.pja/1195510210)
- [RIMS Kôkyûroku 1060-10](https://www.kurims.kyoto-u.ac.jp/%7Ekyodo/kokyuroku/contents/pdf/1060-10.pdf)
- [Linear independence of certain numbers in base b (arXiv 2205.15601)](https://arxiv.org/pdf/2205.15601)
- [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
