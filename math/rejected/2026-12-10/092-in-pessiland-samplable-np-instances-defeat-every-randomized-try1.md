# In Pessiland, samplable NP instances defeat every randomized algorithm somewhere, yet every polynomial-time function can be inverted with noticeable probability infinitely often

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [092-in-pessiland-samplable-np-instances-defeat-every-randomized-try1.lean](092-in-pessiland-samplable-np-instances-defeat-every-randomized-try1.lean)

## Result
There is a language `L` in NP and a polynomial-time sampler `S` with seed length `m` such that the following holds. Let `A` be any randomized polynomial-time algorithm that receives an instance `x = S(1^n; s)`, `1^n`, `1^k` and `q(n+k)` random bits. Then for some size `n`, some failure parameter `k ≥ 1` and some sampled instance, `A` fails to output the correct bit with probability at least `1/4`. Failing means giving a wrong bit or giving no answer. So the hardness is not just an averaging effect: for each algorithm there is a single samplable instance that defeats it.

Also, let `F` be any polynomial-time function, viewed as `x ↦ F [x]`. Then there are a probabilistic polynomial-time inverter and an exponent `c` such that, for infinitely many `n`, the inverter finds a preimage of `F` on a uniform `n`-bit input with probability at least `1/n^c`.

## How it follows from the hypothesis
1. Unfold the hypothesis. This gives `L`, `S` and `m` with `L ∈ NP`, `S` polynomial-time and `¬ InAvgBPP L S m`. It also gives the fact that no one-way function exists.
2. Two facts about `prob`:
   - It is monotone under implication of predicates (`prob_mono`, which uses an injection of finite subtypes).
   - It is zero when no string of the right length satisfies the predicate (`prob_eq_zero`).
3. The empty output `[]` is never the correct answer, because `answer L x` is a list of length one (`nil_ne_answer`).
4. First part. Suppose some polynomial-time `A` with polynomial `q` had error probability strictly below `1/4` on every sampled instance, for every `n` and every `k ≥ 1`. Then `A` would be an errorless heuristic scheme:
   - The event "wrong answer and not `[]`" is contained in "wrong answer", so `prob_mono` gives the first condition.
   - By step 3, the event "`A` outputs `[]`" is contained in "wrong answer". So its probability is below `1/4` on every sampled instance. The set of seeds where it reaches `1/4` is therefore empty, and by `prob_eq_zero` that set has probability `0 ≤ 1/k`.

   So `(L, S)` would lie in AvgBPP, which contradicts step 1.
5. Second part. For a polynomial-time `F`, the function `x ↦ F [x]` meets the efficiency clause of `IsOneWay`, with `F` itself as the witness. Since no one-way function exists, the security clause must fail. Pushing the negation through gives the inverter `A`, the polynomial `q` and the exponent `c` that the result describes.

## Why the hypothesis is needed
The first part implies that NP has no randomized polynomial-time algorithm, even one only asked to handle instances from a samplable distribution. In particular it implies P ≠ NP, which is open. The second part says that no candidate function, whether based on factoring, lattices or anything else, is a strong one-way function. That is also open. Each part rests on one half of the Pessiland hypothesis. The new step is that average-case hardness alone forces, for each algorithm, a single sampled instance that it gets wrong or leaves unanswered with probability at least 1/4.

```lean
def Result : Prop :=
  (∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧
    ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∃ n k : ℕ, 1 ≤ k ∧ ∃ s : List Bool, s.length = m.eval n ∧
        (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s]))) ∧
  ∀ (F : List (List Bool) → List Bool), PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
      ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
          F [A [unary n, F [z.take n], z.drop n]] = F [z.take n])
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text describes the Lean `Result` correctly, including the "infinitely often" reading, which is ∀N ∃n ≥ N. The phrase "not just an averaging effect" is spin, though. The first conjunct is *weaker* than average-case hardness, not stronger.
- **First conjunct.** It says that for every PPT algorithm A, some instance in the support of S makes A wrong, or makes it output "don't know", with probability ≥ 1/4. That is worst-case hardness restricted to the support of S, roughly NP ⊄ BPP. It is just the contrapositive of the standard fact that average-case hard implies worst-case hard: an algorithm that is correct on every instance is trivially an errorless heuristic scheme. The proof shows exactly this, using `[] ≠ answer` and an empty failure set of probability 0. So the "new step" the English claims is a routine weakening of the hypothesis's first conjunct. It does not add anything to it.
- **Second conjunct.** This is just `¬∃ f, IsOneWay f` with the negation pushed through the quantifiers, using the observation that x ↦ F [x] meets the efficiency clause. It restates the hypothesis.
- **Overall.** `Result` is the hypothesis with half of it weakened and half of it restated. The hypothesis is only used decoratively. Nothing beyond its unfolded definition is derived.
- **Novelty.** Impagliazzo's five-worlds framework, and the standard implications distNP ⊄ AvgBPP ⇒ NP ⊄ BPP and "no OWF ⇒ every poly-time function is inverted with noticeable probability infinitely often", are textbook material. Search: "Impagliazzo five worlds Pessiland average-case hardness implies worst-case …".
- **Sources:**
  - [Impagliazzo 1995, Columbia copy](https://www.cs.columbia.edu/~tal/3261/Impagliazzo5worlds.pdf)
  - [UvA lecture notes (Pessiland: distNP ⊄ distP, no OWFs)](https://staff.science.uva.nl/r.dehaan/complexity2023/files/lecture13.pdf)
  - [SFU scribe notes](https://www2.cs.sfu.ca/~kabanets/881/scribe_notes/lec8.pdf)
  - [Cornell news piece on Liu–Pass](https://cs.cornell.edu/node/12262)
- **Verdict:** not worth keeping.
