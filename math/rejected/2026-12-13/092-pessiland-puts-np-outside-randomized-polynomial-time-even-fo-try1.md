# Pessiland puts NP outside randomized polynomial time, even for algorithms that may abstain

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [092-pessiland-puts-np-outside-randomized-polynomial-time-even-fo-try1.lean](092-pessiland-puts-np-outside-randomized-polynomial-time-even-fo-try1.lean)

## Result
Some language in NP has no randomized polynomial-time decider, even one that is allowed to say "don't know". Fix any polynomial-time algorithm `A` and any polynomial number of coins `q`. Run `A` on input `x`, together with unary parameters `1^n` and `1^k` (k ≥ 1) and random coins. Then `A` cannot meet both of these conditions on every input:
- it gives a wrong (non-abstaining) answer with probability at most 1/4, and
- it abstains with probability below 1/4.

This is a worst-case statement covering all of NP's inputs. It implies NP ⊄ BPP, because a BPP algorithm with error below 1/4 also abstains with probability below 1/4. It is stronger than the listed consequence P ≠ NP.

## How it follows from the hypothesis
1. From the hypothesis, take the NP language `L`, the polynomial-time sampler `S` and the seed-length polynomial `m` for which `(L, S)` is not in AvgBPP.
2. Suppose some polynomial-time `A` with coin polynomial `q` decides `L` with abstention on every input. We show that `A`, with the same `q`, is an errorless heuristic scheme for `(L, S)`.
3. Error condition: for each seed `s`, apply the worst-case guarantee to the input `x = S(1^n; s)`. This gives exactly the bound that "wrong and not abstaining" has probability at most 1/4.
4. Abstention condition: on every input, `A` abstains with probability strictly below 1/4. So no seed `s` satisfies "abstains with probability at least 1/4". The set of such seeds is empty, its probability is 0 (lemma `prob_eq_zero`), and 0 ≤ 1/k.
5. So `(L, S)` would be in AvgBPP, which contradicts step 1.

## Why the hypothesis is needed
Proving NP ⊄ BPP outright would settle a central open problem: it implies P ≠ NP. Nothing in Mathlib comes close to that. The proof uses the average-case hardness half of Pessiland, and the key step is turning a worst-case decider into an average-case one. The "no one-way functions" half is not used, so the Result also holds in Heuristica. That is why no converse is claimed.

```lean
/-- `A`, using `q.eval (n + k)` random coins, decides `L` in the worst case while being
allowed to abstain (output the empty string): on every input it is wrong without
abstaining with probability at most `1/4`, and abstains with probability below `1/4`. -/
def DecidesWithAbstention (L : Set (List Bool)) (A : List (List Bool) → List Bool)
    (q : Polynomial ℕ) : Prop :=
  ∀ x : List Bool, ∀ n k : ℕ, 1 ≤ k →
    prob (q.eval (n + k)) (fun r =>
      A [x, unary n, unary k, r] ≠ answer L x ∧
      A [x, unary n, unary k, r] ≠ []) ≤ 1 / 4 ∧
    prob (q.eval (n + k)) (fun r => A [x, unary n, unary k, r] = []) < 1 / 4

/-- Some NP language has no randomized polynomial-time decider, even one allowed to
abstain. -/
def Result : Prop :=
  ∃ L : Set (List Bool), InNP L ∧
    ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ),
      PolyTime A → ¬ DecidesWithAbstention L A q
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The first part of the English matches `Result`: there is an NP language with no polynomial-time `A`, `q` satisfying `DecidesWithAbstention` for all `x`, `n`, and `k ≥ 1`. The commentary around it overclaims, though. In `DecidesWithAbstention` the number of coins is `q.eval (n + k)`, and that depends only on the unary parameters `n` and `k`, never on `|x|`. Set n = 0 and k = 1 and the algorithm must be correct on every `x` of every length using only q(1) coins, which is a constant. Since there are only 2^{q(1)} coin strings, they can all be enumerated in polynomial time, so `DecidesWithAbstention` puts L in roughly P, and the converse holds too. That makes `Result` essentially "NP ⊄ P" written in a randomized-looking form.
- The claim "it implies NP ⊄ BPP" is unjustified. A BPP algorithm needs poly(|x|) coins, but this model only gives it q(n+k), so a BPP decider does not produce a witness to `DecidesWithAbstention`. The contrapositive argument fails.
- "It is stronger than the listed consequence P ≠ NP" is false for the same reason. `Result` is about as strong as P ≠ NP, which the hypothesis entry already lists.

The English overstates what the Lean says, so the answer is NO.

**FROM_WILD.** The proof uses only the `NPHardOnAverage` conjunct, and the authors say so themselves ("the 'no one-way functions' half is not used, so the Result also holds in Heuristica"). The wild part of Pessiland is that both conjuncts hold together: average-case hardness and no one-way functions. That part does nothing here. What remains is the textbook fact that average-case hardness implies worst-case hardness: a worst-case decider is automatically an errorless average-case heuristic, so the abstention set is empty. In effect the result is a special case of a non-wild conjunct, combined with a trivial known implication. The answer is NO.

**NOVELTY.** "Average-case hard ⇒ worst-case hard" is folklore. It is built into Impagliazzo's ordering of the five worlds, where Pessiland and Heuristica both satisfy NP ⊄ BPP/P, and into the standard definitions of HeurBPP/AvgBPP (Bogdanov–Trevisan; Kabanets's lecture notes put Heuristica as "NP ⊄ BPP but (NP,U) ⊆ HeurBPP"). My search found the standard framing in these sources, but none of them states this implication as a lemma, which fits its status as folklore. Nothing new here.

Search: "average-case hardness of NP implies NP not in BPP Impagliazzo five worlds Heuristica Pessiland errorless heuristic AvgBPP".

Sources:
- [Impagliazzo 1995, A Personal View of Average-Case Complexity (Columbia copy)](https://www.cs.columbia.edu/~tal/3261/Impagliazzo5worlds.pdf)
- [Fortnow, Impagliazzo's Five Worlds (blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
- [Kabanets lecture notes, SFU](https://www2.cs.sfu.ca/~kabanets/881/scribe_notes/lec8.pdf)
- [Russell, five worlds notes](https://www.cs.mun.ca/~kol/courses/6743-w15/papers/russell-fiveworlds.pdf)
- [de Haan complexity lecture 12](https://staff.science.uva.nl/r.dehaan/complexity2026/files/lecture12.pdf)
