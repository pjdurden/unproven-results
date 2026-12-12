# Without one-way functions, every polynomial-time map has an efficient second-preimage finder, up to its image density

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [092-without-one-way-functions-every-polynomial-time-map-has-an-e-try2.lean](092-without-one-way-functions-every-polynomial-time-map-has-an-e-try2.lean)

## Result
Take any polynomial-time map f on bit strings. There is a probabilistic polynomial-time algorithm A, a polynomial q and a constant c with the following property for infinitely many n. Draw x uniformly from the strings of length n and give A the inputs 1^n and f(x). Then A outputs a different string x' ≠ x with f(x') = f(x) with probability at least

  n^(-c) - |f({0,1}^n)| / 2^n,

where |f({0,1}^n)| is the number of distinct values f takes on strings of length n.

So the result holds whenever f shrinks its input, even by a few bits. For example, if f maps n bits to n/2 bits, the loss term is at most 2^(-n/2). In that case A breaks target collision resistance for f. So no polynomial-time compressing map is a universal one-way hash function. This holds even in the weak sense: A succeeds with noticeable probability on infinitely many lengths.

## How it follows from the hypothesis
1. By the hypothesis, f is not one-way. Since f is polynomial-time, negating `IsOneWay f` gives a polynomial-time A, a polynomial q and a constant c with the following property. For infinitely many n ≥ 1, A finds a preimage of f(x) with probability at least 1/n^c. Call this event "hit". The random string z is x (the first n bits) followed by the coins r.
2. Lemmas `take_ofFn_eq` and `drop_ofFn_eq`: for z of length n + Q, the first n bits and the remaining Q bits are again uniform strings indexed by `Fin n` and `Fin Q`.
3. Counting lemma `card_self_hit`. Let "self" be the event that A outputs x itself. On that event the map z ↦ (f(x), r) is injective: x = A(1^n, f(x), r) is fixed by (f(x), r), and z = x ++ r. The pairs (f(x), r) lie in (image of f on length n) × {0,1}^Q. So the event has at most |image| · 2^Q elements.
4. `prob_self_hit`: dividing by 2^(n+Q), the probability of "self" is at most |image| / 2^n.
5. `prob_le_add` (a union bound): "hit" is contained in the union of "hit and output ≠ x" and "self". So P(hit) ≤ P(second preimage) + P(self).
6. Linear arithmetic on steps 1, 4 and 5 gives P(second preimage) ≥ 1/n^c - |image|/2^n at each of the infinitely many good n.

## Why the hypothesis is needed
Suppose a one-way function g exists. Define f to apply g to the first half of its input and drop the rest. This f is polynomial-time, and its image on length n is at most a 2^(-n/2) fraction of all strings. Suppose A finds a second preimage x' of f(x). Then g(first half of x') = g(first half of x), which inverts g on a uniform input. So A would invert g with noticeable probability for infinitely many n, contradicting one-wayness. The Result therefore fails in any world with one-way functions, and it cannot be proved without the "no one-way functions" half of Pessiland. The polynomial-time algorithm in the proof comes only from that half. The counting in steps 3 to 5 then upgrades plain inversion to the stronger guarantee: a preimage different from x.

```lean
/-- Number of distinct values `f` takes on bit strings of length `n`. -/
def imageCount (f : List Bool → List Bool) (n : ℕ) : ℕ :=
  Nat.card (Set.range (fun x : Fin n → Bool => f (List.ofFn x)))

/-- Every polynomial-time map admits a polynomial-time second-preimage finder that, for
infinitely many `n`, succeeds on uniform `x` of length `n` with probability at least
`1/n^c` minus the image density of `f` on length `n`. -/
def Result : Prop :=
  ∀ f : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧ ∃ c : ℕ,
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c - (imageCount f n : ℝ) / 2 ^ n ≤
          prob (n + q.eval n) (fun z =>
            f (A [unary n, f (z.take n), z.drop n]) = f (z.take n) ∧
            A [unary n, f (z.take n), z.drop n] ≠ z.take n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what the Lean `Result` says. For every polynomial-time f there is a polynomial-time A, a polynomial q and a constant c. For infinitely many n ≥ 1, A gets 1^n, f(x) and its coins, and it outputs a different preimage with probability at least n^(-c) − |Im f_n|/2^n. The "so no compressing map is a UOWHF" part is commentary, not an extra claim. It is also loose: a UOWHF is a keyed family, and here f is a single map. Still, nothing in it claims more than Result.
- **From the wild part: no.** (1) The proof never uses `NPHardOnAverage`. It only uses the second half of the hypothesis, "no one-way functions exist." What makes Pessiland strange is having both halves together: NP hard on average *and* no OWFs. Here the NP half is decoration, so this is really a statement about the weaker assumption "no OWF," which Heuristica and Algorithmica also satisfy. (2) Even given "no OWF," the step is close to a restatement. Negating `IsOneWay f` hands you an inverter A directly. The only new work is a counting bound: A can output x itself with probability at most |Im|/2^n, and a union bound finishes it. That is textbook folklore. (3) Their "why the hypothesis is needed" section only shows that the no-OWF half is needed, not the NP half. So the hypothesis is used as a known implication (no OWF ⇒ every efficiently computable f can be inverted infinitely often), followed by a routine counting step.
- **Novelty: known.** "UOWHF ⇒ OWF" is the easy direction of the classic equivalence. Rompel (STOC 1990) proved the hard direction, OWF ⇒ UOWHF. Its contrapositive is that without OWFs, target-collision resistance fails for compressing functions. Turning an inverter into a second-preimage finder on a shrinking function, by noting that the preimage it finds is rarely x itself, is the standard argument in Naor–Yung 1989, Katz–Koo, and the inaccessible-entropy papers. Search run: "universal one-way hash functions imply one-way functions inverter finds second preimage compressing function." It returned Rompel's paper, the Princeton COS598D notes, and Haitner et al.'s Inaccessible Entropy II, all treating the easy direction as known. None of these hits spelled out the inverter-to-second-preimage step, so that step is attributed from standard knowledge rather than confirmed by a source here.
- **Verdict:** not worth keeping. It is a weaker, folklore consequence of half of the hypothesis, and the Pessiland-specific part (hard NP problems on average) plays no role.

Sources:
- [Rompel 1990 (Princeton COS598D copy)](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/Rompel.pdf)
- [COS598D scribe notes on UOWHFs](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/scribe4.pdf)
- [Inaccessible Entropy II: IE Functions and Universal One-Way Hashing](https://arxiv.org/pdf/2105.01459)
- [Naor–Yung, Universal One-Way Hash Functions and their Cryptographic Applications](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/uowhf_abs.html)
- [Katz–Koo, ePrint 2005/328](https://eprint.iacr.org/2005/328)
