# Real-time printability forces the transcendence of the binary theta number Σ_{n≥1} 2^{-n(n+1)/2}

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [091-real-time-printability-forces-the-transcendence-of-the-binar-try2.lean](091-real-time-printability-forces-the-transcendence-of-the-binar-try2.lean)

## Result
The real number

  θ = Σ_{m≥0} (1/2)^((m+1)(m+2)/2) = 1/2 + 1/8 + 1/64 + 1/1024 + … = Σ_{n≥1} 2^{-n(n+1)/2} = 0.1010010001000…₂

is transcendental.

## How it follows from the hypothesis
1. **Lacunary form.** Define P by P 0 = 0 and P (k+1) = P k + k + 2. By induction, 2(P m + 1) = (m+1)(m+2), so (m+1)(m+2)/2 = P m + 1. Therefore θ = Σ_k (1/2)^(P k + 1). In binary, θ has a 1 in place P k + 1 for each k and 0 in every other place.
2. **A real-time two-stack printer.** The machine is a Mathlib `Turing.TM2` with:
   - two stacks over `Unit`;
   - labels `Bool`, which say which stack is the source;
   - state `Bool`, which records whether the last pop succeeded.

   Each label has one instruction: pop the source and record whether that worked, push onto the other stack, then keep the label if the pop worked and swap it if not. The machine prints 0 when the pop worked and 1 when it did not. An explicit sequence of configurations shows that the machine never halts and prints exactly one digit per step. So its digit stream `dig` is real-time computable.
3. **What it prints.** On stack heights the machine acts as (a+1,b) ↦ (a,b+1) and (0,b) ↦ (b+1,0). Induction on time sorts every time n into one of two cases:
   - n = P k, and the heights are (0,k); or
   - n = P k + 1 + j with j ≤ k, and the heights are (k+1−j, j).

   P is strictly increasing, so `dig n = 1` exactly when n is in the range of P.
4. **The stream is θ's expansion.** Each term satisfies (1/2)^(P k+1) ≤ (1/2)^(k+1), and the inequality is strict at k = 1. So 0 ≤ θ < 1, which gives fract θ = θ. P is injective, so a HasSum over the support of `dig` becomes a HasSum over k. Therefore `dig` is a base-2 expansion of fract θ, and θ is real-time computable in base 2.
5. **Apply the hypothesis.** θ is rational or transcendental.
6. **θ is irrational.** Suppose θ = Z/Q. Let E = 2^(P Q + 1), and let T be the tail after the first Q+1 terms.
   - Q·E·T = E·Z − Q·N for some natural number N, because E·(1/2)^(P i+1) = 2^(P Q − P i) for i ≤ Q. So Q·E·T is an integer.
   - T > 0.
   - The gap estimate P(n+Q+1) ≥ P Q + Q + 2 + n gives E·T ≤ (1/2)^(Q+1).
   - Since Q < 2^(Q+1), it follows that 0 < Q·E·T < 1.

   No integer lies strictly between 0 and 1, so θ is irrational. With step 5, θ is transcendental.

## Why the hypothesis is needed
θ is a value of a Jacobi theta-type series. It is not a Liouville number: its exponents grow only quadratically, so Mathlib's Liouville criterion does not apply. Mathlib has no other tool that proves transcendence for series like this one. The known unconditional route goes through deep transcendence results for theta functions, and none of those are formalized. Here the transcendence comes entirely from the hypothesis that real-time printable numbers are never irrational algebraic numbers. The hypothesis is combined with an explicit two-stack real-time machine and an elementary irrationality argument.

```lean
def Result : Prop :=
  Transcendental ℚ (∑' m : ℕ, (1 / 2 : ℝ) ^ ((m + 1) * (m + 2) / 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim is that θ = Σ_{n≥1} 2^{-n(n+1)/2} is transcendental. The Lean `Result` says exactly that, since Σ_{m≥0} (1/2)^{(m+1)(m+2)/2} = Σ_{n≥1} 2^{-n(n+1)/2}. The title's "real-time printability forces…" describes how it was proved. It does not add anything to the statement, so nothing beyond Result is claimed.
- **From the wild part.** The proof does use the hypothesis in a real way: it builds an explicit two-stack real-time machine and proves θ irrational. But the result is already known without the hypothesis. θ = T_2(1/2), where T_q(z) = Σ z^n q^{-n(n-1)/2} is the Tschakaloff series. In theta form it is (2^{1/8}/2)·θ₂(2^{-1/2}) with nome q = 2^{-1/2}, which is algebraic. Nesterenko's 1996 theorem on modular functions covers theta values at algebraic nomes, and Bertrand and Duverney–Nishioka–Nishioka–Shiokawa (1996–97) derived theta transcendence from it. That gives transcendence for this sum. A Kyoto RIMS survey says the special case T_q(q^k) follows from Nesterenko's results, and z = 1/2 = 2^{-1} is that case.
- **Wrong claim in the submission.** It says the known unconditional route is "unformalized deep results". That only shows the result isn't in Mathlib. The mathematics is not open. My rubric says to answer NO when the result follows from known mathematics.
- **Weak use of the hypothesis.** The hypothesis is applied to a single, hand-built real-time sequence. That makes it close to an instantiated special case. Also, the hypothesis is a strong open conjecture, and it is being used to recover a theorem that has been known for decades.
- **Verdict.** Don't keep it. The construction is a nice exercise showing the theta-binary number is real-time computable. It is folklore that such lacunary sequences are real-time computable, and Hartmanis–Stearns discussions mention examples of this kind. The conditional result itself adds nothing.
- **Searches and caveat.** I ran one search: "transcendence of sum 2^{-n(n+1)/2} theta series Nesterenko Duverney Nishioka Shiokawa". I did not find a paper that states transcendence of this exact sum explicitly. The KNOWN verdict rests on it being a special case of the Nesterenko/DNNS theta results, through the T_q(q^k) remark.

Sources:
- [Duverney–Nishioka–Nishioka–Shiokawa, Transcendence of Jacobi's theta series (Proc. Japan Acad.)](https://projecteuclid.org/download/pdf_1/euclid.pja/1195510210)
- [Kyoto RIMS Kokyuroku 1060-10 (Tschakaloff series; T_q(q^k) follows from Nesterenko)](https://www.kurims.kyoto-u.ac.jp/%7Ekyodo/kokyuroku/contents/pdf/1060-10.pdf)
- [Kyoto RIMS Kokyuroku 1665-08](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1665-08.pdf)
- [Kyoto University repository paper](https://repository.kulib.kyoto-u.ac.jp/server/api/core/bitstreams/6268aba8-5104-456c-884f-15a539c7a88a/content)
- [arXiv math/0506086](https://arxiv.org/pdf/math/0506086)
- [Hartmanis–Stearns conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
