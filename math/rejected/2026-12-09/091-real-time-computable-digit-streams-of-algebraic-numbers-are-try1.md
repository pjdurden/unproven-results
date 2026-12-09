# Real-time computable digit streams of algebraic numbers are eventually periodic

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [091-real-time-computable-digit-streams-of-algebraic-numbers-are-try1.lean](091-real-time-computable-digit-streams-of-algebraic-numbers-are-try1.lean)

## Result
Take a base b ≥ 2 and a digit sequence d that a multi-stack machine can print in real time, one digit per step. Suppose d is a base-b expansion of the fractional part of an algebraic number x. Then d is eventually periodic: there are N and p > 0 with d(n+p) = d(n) for every n ≥ N.

The Result covers every expansion of x that a real-time machine can print, not just one chosen expansion. So for an algebraic number, every digit stream a real-time machine prints is eventually periodic, and a machine with no stacks could print it too.

## How it follows from the hypothesis
1. The sequence d and the sum condition show that x is real-time computable in base b. The hypothesis then says x is rational or transcendental. Since x is algebraic, it is not transcendental, so x = q for some rational q.
2. The value y = fract(q) satisfies den(q)·y ∈ ℤ, because q·den(q) = num(q).
3. Define the tails t₀ = y and t_{n+1} = b·t_n − d_n. By induction, t_n is the sum of d(n+k)/b^(k+1) over k. This uses the shift lemma `hasSum_nat_add_iff'`.
4. Compare with the geometric series (b−1)/b^(k+1), whose sum is 1. This gives 0 ≤ t_n ≤ 1. Also, m·t_n is an integer for every n, where m = den(q).
5. Case t_j = 1 for some j. Then t_{j+1} = b − d_j ≥ 1, so t_{j+1} = 1 and d_j = b − 1. By induction, every later digit is b − 1, which gives period 1.
6. Case t_n < 1 for all n. Then t_i = t_j forces d_i = d_j and t_{i+1} = t_{j+1}. The reason is that d_i = b·t_i − t_{i+1} lies in the half-open interval (b·t_i − 1, b·t_i], and that interval contains only one natural number.
7. The integers ⌊m·t_n⌋ = m·t_n all lie in the finite set [0, m]. By pigeonhole there are i < j with t_i = t_j. By step 6 and induction, t_{i+k} = t_{j+k} and d_{i+k} = d_{j+k}, so d has period j − i from i on.

## Why the hypothesis is needed
Suppose some real-time machine printed a non-periodic expansion of an irrational algebraic number such as √2. The Result rules this out, but nothing else known does. Eventually periodic expansions always give rationals, so the Result together with that elementary fact implies the Hartmanis–Stearns conjecture, which is open. Steps 2 to 7 work only for rational values. The hypothesis is the only step that turns "algebraic" into "rational".

```lean
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ x : ℝ, IsAlgebraic ℚ x →
      HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x) →
      ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → d (n + p) = d n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The main "Result" paragraph matches the Lean statement. It covers every real-time-printable expansion d of fract(x), with x algebraic, and concludes that d is eventually periodic. But the English goes further than `Result`. It also claims "a machine with no stacks could print it too", which is a statement about a finite-state real-time machine. That claim is true but easy, and `Result` never says it. The text also claims that `Result` implies the open conjecture. That claim is correct, but it is commentary, not part of `Result`. Since the rule is "no more", this is a NO.
- **FROM_WILD:** `Result` is just the Hypothesis restated. Going from Hypothesis to `Result` only uses the fact that a rational number's base-b expansion is eventually periodic (steps 2–7). Going from `Result` back to Hypothesis only uses the fact that an eventually periodic expansion gives a rational number. The write-up itself says "the Result together with that elementary fact implies the Hartmanis–Stearns conjecture." So `Result` is equivalent to the hypothesis, with a standard rational-number lemma added in each direction, and nothing new comes out of the wild assumption. The proof does need the hypothesis, but only to swap "rational" for "eventually periodic expansion". That counts as a restatement, so the answer is NO.
- **Modelling caveat (does not change the verdict):** The Lean definition uses real-time multi-stack machines (TM2). Two stacks can simulate one tape in real time, so this model is at least as strong as the multitape Turing machines in the original conjecture. The definition is therefore not artificially weak. Adamczewski–Cassaigne–Le Gonidec's abstract says the problem "can be solved in a satisfactory way for the class of multistack machines", which I didn't expect. Their main theorem is about one-stack deterministic pushdown automata. I couldn't extract the PDF text to see exactly which multistack model that sentence means. If it meant unrestricted real-time k-stack machines, `Result` would already be a known theorem, which is one more reason to answer NO.
- **NOVELTY:** The statement "expansions of algebraic irrationals are never real-time computable" is the standard form of the Hartmanis–Stearns problem. Writing it as "the expansion must be eventually periodic" is just the same statement through the rational ⇔ eventually periodic fact, and that fact is noted in the literature.
- **Searches:** I ran one web search for "Hartmanis-Stearns conjecture real-time computable algebraic irrational eventually periodic equivalent formulation". I fetched the arXiv 1601.02771 abstract twice, and my attempt to read the PDF text failed.

Sources:
- [Hartmanis–Stearns conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
- [Adamczewski–Cassaigne–Le Gonidec, "On the computational complexity of algebraic numbers: the Hartmanis–Stearns problem revisited" (arXiv)](https://arxiv.org/abs/1601.02771)
- [Same paper, published in Trans. AMS 2020](https://www.ams.org/journals/tran/2020-373-05/S0002-9947-2020-07915-X/home.html)
- [Adamczewski–Bugeaud, "On the complexity of algebraic numbers I"](https://arxiv.org/pdf/math/0511674)
- [R. J. Lipton, "A conjecture of Hartmanis"](https://rjlipton.com/2009/02/24/a-conjecture-of-hartmanis/)
