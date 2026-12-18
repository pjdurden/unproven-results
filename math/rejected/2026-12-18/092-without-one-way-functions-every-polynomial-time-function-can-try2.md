# Without one-way functions, every polynomial-time function can be inverted infinitely often by a deterministic algorithm with advice

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [092-without-one-way-functions-every-polynomial-time-function-can-try2.lean](092-without-one-way-functions-every-polynomial-time-function-can-try2.lean)

## Result
Assume Pessiland. Take any function `x ↦ G(x)` that is computable in polynomial time. Then there are a polynomial-time algorithm `A`, a polynomial `q` and a constant `c` with the following property. For infinitely many input lengths `n` there is one fixed advice string `a` of length `q(n)` such that the deterministic procedure `y ↦ A(1^n, y, a)` finds a preimage of `G(x)` for at least a `1/n^c` fraction of all inputs `x` of length `n`. The inverter needs no randomness. All of its coins can be fixed in advance as polynomial-size advice that depends only on the input length.

## How it follows from the hypothesis
1. (`main`, first part) Apply the no-one-way-function half of Pessiland to `f x = G [x]`. This `f` is polynomial-time computable, as witnessed by `G` itself, so it is not one-way. Pushing the negation through the definition gives a probabilistic polynomial-time inverter `A`, a polynomial `q` and an exponent `c`. For infinitely many `n`, the probability over a random string `z` of length `n + q(n)` that `A` inverts `f` on `z.take n` with coins `z.drop n` is at least `1/n^c`.
2. (`splitEquiv`, `take_drop_length_append`, `take_drop_append`) A uniform string of length `n + q` is the same as a pair made of a uniform string `x` of length `n` and an independent uniform string `b` of length `q`. This uses `Fin.append`, and the list split `take n` / `drop n` of `ofFn (append x b)` gives back `x` and `b`.
3. (`card_split`) The number of good strings of length `n + q` equals the sum over all coin strings `b` of the number of good `x` for that fixed `b`. This combines an equivalence of subtypes with a sigma-type count.
4. (`exists_good_advice`) This is the averaging step. Suppose every fixed coin string `b` gave success on fewer than `ε·2^n` inputs. Then the sum would be below `ε·2^(n+q)`, so the joint probability would be below `ε`, which contradicts step 1. So some coin string `a` of length `q` reaches success fraction at least `ε`.
5. (`main`, conclusion) Apply step 4 with `ε = 1/n^c` at each of the infinitely many good `n`. That `a` is the advice.

## Why the hypothesis is needed
Suppose one-way functions exist, as in Cryptomania or Minicrypt. Then some polynomial-time function, which can be presented as `x ↦ G [x]`, defeats every probabilistic polynomial-time inverter for all large `n`. A fixed advice string is a special case of random coins: any inverter that works with advice `a` gives a random-coin inverter that succeeds with at least `2^{-q(n)}` times that probability. In those worlds, Result says that every polynomial-time function falls to a uniform algorithm with a fixed advice string. Nothing in that statement can be proved unconditionally, and it cannot be proved without the no-one-way-function half of the hypothesis.

```lean
/-- `f` can be inverted, for infinitely many input lengths `n`, by a fixed deterministic
polynomial-time procedure using an advice string of polynomial length that depends only
on `n`, on at least a `1/n^c` fraction of the inputs of length `n`. -/
def AdviceInvertible (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ a : List Bool, a.length = q.eval n ∧
      1 / (n : ℝ) ^ c ≤ prob n (fun x => f (A [unary n, f x, a]) = f x)

/-- Every polynomial-time computable function is infinitely often invertible with
noticeable success by a deterministic polynomial-time algorithm with advice. -/
def Result : Prop :=
  ∀ G : List (List Bool) → List Bool, PolyTime G → AdviceInvertible (fun x => G [x])
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Lean's `Result` says. There is one polynomial-time `A`, one polynomial `q` and one constant `c`. For infinitely many `n` there is advice `a` of length `q(n)` such that the deterministic `A(1^n, f(x), a)` inverts `f` on at least a `1/n^c` fraction of length-`n` inputs. The title phrase "without one-way functions" only names the premise; the claim itself does not overstate the result.
- **Not from the wild part.** The proof never uses the wild half of Pessiland, "NP is hard on average". It is decoration. What makes Pessiland wild is having both halves at once. `Result` uses only ¬OWF, which on its own is the familiar Heuristica/Algorithmica assumption. From there it negates the definition of a strong OWF, which gives an infinitely-often inverter with noticeable success. It then fixes the coins by the textbook averaging argument: if the success probability over (x, coins) is at least ε, some single coin string reaches ε. That makes `Result` a straight weakening of half the hypothesis.
- **The "why the hypothesis is needed" section is wrong.** Existing uniform OWFs do not refute `Result`. An inverter with advice turns into a uniform randomized inverter only with success `2^{-q(n)}/n^c`, which is negligible, not noticeable. So `Result` could hold in a world with uniformly secure OWFs. It only fails if there are OWFs secure against non-uniform inverters. This makes the claimed link to Pessiland weaker still.
- **Novelty.** "No OWF ⇒ infinitely-often inverter" and "fix the coins as non-uniform advice by averaging" are both standard folklore, found in Goldreich's *Foundations* and Bogdanov–Trevisan's average-case survey. The search turned up related work but no statement worth citing on its own.
- Sources consulted: [Bogdanov–Trevisan, Average-Case Complexity](https://arxiv.org/pdf/cs/0606037); [Hirahara et al., ECCC 2023/035](https://eccc.weizmann.ac.il/report/2023/035/download); [arXiv 2409.12744](https://arxiv.org/pdf/2409.12744); [arXiv 2411.02392](https://arxiv.org/pdf/2411.02392); [CACM highlight](https://cacm.acm.org/?p=227276).
- **Verdict:** not worth keeping.
