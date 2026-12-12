# In Pessiland NP is hard on average, yet a polynomial-time preimage search can tell every length-doubling generator from random

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [092-in-pessiland-np-is-hard-on-average-yet-a-polynomial-time-pre-try1.lean](092-in-pessiland-np-is-hard-on-average-yet-a-polynomial-time-pre-try1.lean)

## Result

Some NP language is hard on average for randomized polynomial-time algorithms under a polynomial-time samplable distribution. Let G be any polynomial-time map with |G(x)| = 2|x|. Then there is a polynomial-time randomized algorithm A and a constant c with the following property. For infinitely many n, running A on 1^n and a string y of length 2n finds a G-preimage of y noticeably more often when y = G(x) for uniform x of length n than when y is uniform of length 2n. The gap in probability is at least 1/n^c - 2^(-n).

The test "A finds a G-preimage of y" is a polynomial-time distinguisher. So no length-doubling generator is pseudorandom against it, and in Pessiland this holds for every candidate generator, not just some.

## How it follows from the hypothesis

1. Split Pessiland into its two parts. The average-case hardness of NP is kept as the first half of the Result.
2. Fix a polynomial-time, length-doubling G. Because one-way functions do not exist, G is not one-way. Pushing the negation through the definition gives a polynomial-time inverter A, a coin-length polynomial q and a constant c. For infinitely many n ≥ 1, the probability that A(1^n, G(x), coins) is a G-preimage of G(x) is at least 1/n^c (`realHit`).
3. Counting bound (`card_bound`, `randHit_le`). Take a uniform string z of length 2n + q(n), split into y = first 2n bits and coins = the rest. Suppose A outputs w with G(w) = y. Since G doubles length and |y| = 2n, we get |w| = n (`hlen`). The map z ↦ (w as an n-bit vector, coins) is injective. The coins give the suffix of z. The vector gives w (`getD_ext`), hence G(w) = y, which is the prefix of z (`List.ofFn_add` splitting). So the success set has at most 2^n · 2^q(n) elements, and its probability is at most 2^n · 2^q / 2^(2n+q) = 2^(-n).
4. Subtract: at each of the infinitely many n from step 2, realHit - randHit ≥ 1/n^c - 2^(-n).

## Why the hypothesis is needed

The second half alone says that no length-doubling polynomial-time map is pseudorandom, even against preimage-search tests. If a length-doubling one-way function existed, that function would itself violate this property. So proving the property without assumptions would rule out a standard cryptographic object that is widely believed to exist. The step that makes it true is step 2, which is exactly the "no one-way functions" half of Pessiland. The counting in step 3 then turns inversion into distinguishing. The first half (NP hard on average) is open and cannot be proved outright either. Together the two halves are the Pessiland picture: hard problems with no pseudorandomness.

```lean
/-- `G` doubles the length of its input. -/
def LengthDoubling (G : List Bool → List Bool) : Prop :=
  ∀ x : List Bool, (G x).length = 2 * x.length

/-- Probability that the search `A` finds a `G`-preimage of `G x`, for uniform `x` of length `n`. -/
def realHit (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (q : Polynomial ℕ) (n : ℕ) : ℝ :=
  prob (n + q.eval n) (fun z => G (A [unary n, G (z.take n), z.drop n]) = G (z.take n))

/-- Probability that the search `A` finds a `G`-preimage of a uniform `y` of length `2n`. -/
def randHit (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (q : Polynomial ℕ) (n : ℕ) : ℝ :=
  prob (2 * n + q.eval n)
    (fun z => G (A [unary n, z.take (2 * n), z.drop (2 * n)]) = z.take (2 * n))

/-- Every polynomial-time length-doubling map is distinguished from random by a
polynomial-time preimage search, with advantage at least `1/n^c - 2^(-n)` infinitely often. -/
def NoGeneratorFoolsPreimageSearch : Prop :=
  ∀ G : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = G x) →
    LengthDoubling G →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧ ∃ c : ℕ,
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c - 1 / (2 : ℝ) ^ n ≤ realHit G A q n - randHit G A q n

def Result : Prop := NPHardOnAverage ∧ NoGeneratorFoolsPreimageSearch
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches Lean `Result`. The first half is `NPHardOnAverage`, copied word for word. The second half says: for every poly-time G with |G(x)| = 2|x|, there are a poly-time A, a polynomial q and a constant c such that, for infinitely many n ≥ 1, realHit − randHit ≥ 1/n^c − 2^(−n). The English says exactly this, and the phrase "for infinitely many n" correctly matches `∀ N, ∃ n ≥ N`. It claims nothing extra.
- **FROM_WILD: NO.**
  - The first conjunct is a hypothesis conjunct copied over unchanged, so it adds nothing.
  - The second conjunct only unpacks ¬∃OWF for the special case of length-doubling G. Not being one-way gives an inverter that succeeds with probability ≥ 1/n^c infinitely often. A counting bound that needs no assumption then shows a uniform 2n-bit y has a preimage with probability ≤ 2^(−n). This is the easy textbook direction: "a length-doubling PRG is a one-way function," read in contrapositive.
  - So the Result is a weakened special case of the hypothesis plus a standard counting step. The wild part's content (no OWFs, and in particular no PRGs) goes in and comes out essentially unchanged. The NP-hardness half plays no role in the second conjunct. Nothing ties the two halves together, so "Pessiland" here is just the two halves joined by ∧.
  - Note: the distinguisher A' ("A finds a preimage of y") is not even argued to be poly-time inside `Result`. The statement only compares hit probabilities, which makes it weaker still.
- **NOVELTY: KNOWN.** That a PRG implies a OWF through a preimage-finding distinguisher is standard. The non-trivial converse is the HILL theorem (Håstad–Impagliazzo–Levin–Luby). The proof also appears in Goldreich's *Foundations of Cryptography* Vol. 1, Section 3.3.6. Search run: "pseudorandom generator implies one-way function proof inverter distinguisher length-doubling".
  - https://en.wikipedia.org/wiki/Pseudorandom_generator_theorem
  - https://www.cs.princeton.edu/courses/archive/fall07/cos433/lec9.pdf
  - https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf
  - https://www.csc.kth.se/%7Ejohanh/prgfromowf.pdf
- **Verdict:** not worth keeping. It is a restatement plus the trivial direction of PRG ⇔ OWF.
