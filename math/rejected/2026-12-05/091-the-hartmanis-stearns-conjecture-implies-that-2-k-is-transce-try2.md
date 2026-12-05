# The Hartmanis-Stearns conjecture implies that ∑ 2^(−k²) is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [091-the-hartmanis-stearns-conjecture-implies-that-2-k-is-transce-try2.lean](091-the-hartmanis-stearns-conjecture-implies-that-2-k-is-transce-try2.lean)

## Result
Let θ = ∑_{k≥0} 2^(−k²) = 1 + 1/2 + 1/2⁴ + 1/2⁹ + ⋯. If the Hartmanis-Stearns conjecture holds, then θ is transcendental.

The known unconditional proof of this fact uses modular forms: it is the transcendence of Jacobi's theta series at algebraic arguments, which follows from Nesterenko's work. This derivation uses a two-stack machine and an elementary irrationality proof instead.

## How it follows from the hypothesis
1. **The machine.** It has two stacks A and B of unit symbols, two labels p1 and p2, and an internal state made of a flag and an output bit. Each label runs one fixed statement:
   - Under p1, the machine pops A. If that works, it pushes onto B and outputs 0.
   - If A was empty, it pops B. If that works, it pushes A, outputs 0 and moves to p2. If B was also empty, it pushes A, outputs 1 and stays in p1.
   - Under p2, it pops B. If that works, it pushes A and outputs 0. Otherwise it pushes A, outputs 1 and moves to p1.

   An abstract step function `nxt` on (label, |A|, |B|, bit) describes this machine. `step_cf` proves that one TM2 step on the encoded configuration `cf s` gives exactly `cf (nxt s)`.
2. **Counter arithmetic.**
   - `iterB` and `iterC` describe one stack draining into the other.
   - `iterD` shows that 2k+1 steps take (p1,k,0,1) to (p1,k+1,0,1). So after k² steps the state is (p1,k,0,1) (`iterA`).
   - `iterE` shows that every state strictly between these has output bit 0.
   - `exists_sqrt` writes each n+1 as s² + j with 0 ≤ j ≤ 2s.

   Together these show that digit n is 1 exactly when n+1 is a square (`dig_sq`, `dig_ns`). The digit sequence is computable in real time (`dSeq_rt`).
3. **The digits give θ.** The map k ↦ k²+2k is injective, and the digit series is zero off its range. So the series sums to r = ∑_{k≥0} 2^(−(k+1)²) (`dSeq_sum`).
   - θ = 1 + r (`theta_split`).
   - 0 ≤ r < 1. This follows by comparing r termwise with ∑ 2^(−(k+1)) = 1, with strict inequality at k = 1.
   - So fract θ = r, which means θ is computable in real time in base 2.
4. **Applying the hypothesis.** With b = 2, θ is rational or transcendental.
5. **θ is irrational** (`not_rat`). Suppose θ = a/N. Split θ into a head H (the terms up to N) and a tail T (`hsplit`).
   - 2^(N²)·H is an integer.
   - 0 < 2^(N²)·T ≤ 2^(−2N).
   - So 2^(N²)·T·N = 2^(N²)·a − (integer)·N is an integer.
   - Since N < 2^(2N), that integer lies strictly between 0 and 1, which is impossible.
6. Steps 4 and 5 together show that θ is transcendental.

## Why the hypothesis is needed
Mathlib has no transcendence result for θ. Liouville's criterion does not apply, because the gaps between the nonzero binary digits grow only linearly. The only known unconditional proofs use Nesterenko-type algebraic independence for values of modular functions, which Mathlib does not have.

In this derivation the hypothesis does all of the transcendence work. The parts proved directly are that a two-stack machine prints θ's digits in real time and that θ is irrational. Neither of these gives transcendence without the conjecture.

```lean
/-- The real number `∑_{k ≥ 0} 2^{-k²} = 1 + 1/2 + 1/2^4 + 1/2^9 + ...`; after the binary
point its digits are `1` exactly at the positions `k²` (`k ≥ 1`, counting from 1). -/
def squareSum : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ (k ^ 2)

/-- `∑_{k ≥ 0} 2^{-k²}` is a transcendental number. -/
def Result : Prop := Transcendental ℚ squareSum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** `Result` says only `Transcendental ℚ squareSum`, where squareSum = ∑_{k≥0} 2^{-k²}. That is exactly the number θ in the English claim. The English adds no stronger statement.

**Not from the wild part.** The Result is a known theorem with no hypothesis needed. Duverney, Nishioka, Nishioka and Shiokawa (Proc. Japan Acad. 1996, "Transcendence of Jacobi's Theta Series") proved that ∑ α^{n²} is transcendental for every algebraic α with 0 < |α| < 1. Bertrand proved it independently. Both rely on Nesterenko's 1996 theorem. Setting α = 1/2 gives θ, possibly up to a rational shift. The writeup admits this itself. The only reason to bring in the Hartmanis–Stearns conjecture is that Mathlib lacks Nesterenko's theorem, which is a gap in the library, not a mathematical one.

The conjecture is also used in a purely instantiated way. You build one real-time machine for one specific number, apply the conjecture with b = 2, and rule out rationality by hand. This is just the textbook special case of the conjecture, "real-time computable implies rational or transcendental," applied to the binary expansion 0.1001000010000001…. Square-indicator sequences are the standard example of real-time computable sequences. So the implication says nothing new about the conjecture, and its conclusion was already known to be true. The Lean work is real: the TM2 counter machine and the irrationality proof. But nothing mathematical is gained, so it is not worth keeping as a "consequence" of the conjecture.

**Searches.** I ran one query: "transcendence of sum 2^{-n^2} Nesterenko theta Duverney Nishioka Shiokawa". I did not open the full text of the 1996 paper. The attribution comes from search summaries and surveys.

Sources:
- [Duverney–Nishioka–Nishioka–Shiokawa, Transcendence of Jacobi's Theta Series, Proc. Japan Acad. 1996](https://projecteuclid.org/download/pdf_1/euclid.pja/1195510210)
- [RIMS Kôkyûroku survey 1060-10](https://www.kurims.kyoto-u.ac.jp/%7Ekyodo/kokyuroku/contents/pdf/1060-10.pdf)
- [arXiv 2205.15601](https://arxiv.org/pdf/2205.15601)
- [Words and Transcendence, arXiv 0908.4034](https://arxiv.org/pdf/0908.4034)
- [Hartmanis–Stearns conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
