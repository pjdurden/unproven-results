# Codes of length n+1 and distance n over n symbols miss the Singleton bound by at least two when n is not a prime power

- Hypothesis: #65 Prime power conjecture for projective planes ([file](../../hypotheses/065-prime-power-conjecture-for-projective-planes.md), [Lean](../../formal/H065.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [065-codes-of-length-n-1-and-distance-n-over-n-symbols-miss-the-s-try1.lean](065-codes-of-length-n-1-and-distance-n-over-n-symbols-miss-the-s-try1.lean)

## Result
Let n ≥ 2 be an integer that is not a prime power. Let C be a set of words of length n+1 over an alphabet of n symbols, such that any two distinct words agree in at most one position (minimum Hamming distance at least n). Then |C| ≤ n² - 2.

The Singleton bound gives only |C| ≤ n². The result says that for every alphabet size that is not a prime power, neither n² nor n² - 1 can occur.

## How it follows from the hypothesis
1. Two positions determine a word of C, so projecting to two positions is injective and |C| ≤ n². It remains to exclude n² and n² - 1.
2. Suppose |C| = n² - 1. By counting, each position i has a symbol a(i) that is used by fewer than n words.
3. For i ≠ j, some pair (a(i), b) is absent at positions (i, j), since otherwise a(i) would be used n times. In the same way some pair (c, a(j)) is absent.
4. Only one of the n² pairs is absent, so these two coincide and (a(i), a(j)) is the absent pair. Hence no word of C agrees with the word a in two positions. Adding a to C gives a code with n² words.
5. Suppose |C| = n². Projection to any two positions is now bijective. Take as points the words and one ideal point for each position. Take as lines the pairs (position, symbol) and one ideal line. Any two lines meet, and there are equally many points and lines, so this is a projective plane.
6. Counting points shows that its order is n. The hypothesis makes n a prime power, a contradiction.

## Why the hypothesis is needed
Every projective plane of order n produces such a code with n² words. Choose a line l, use its n+1 points as positions, and record each point off l by the lines joining it to the points of l. So the result fails at the order of any plane that is not of prime power order. This is proved as `reverse`: the result implies the hypothesis, so it cannot be established without settling the conjecture.

```lean
/-- Any two words of the code that agree in two different positions are equal,
so distinct words have Hamming distance at least `n`. -/
def TwoDetermined (n : ℕ) (C : Finset (Fin (n+1) → Fin n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ i j : Fin (n+1), i ≠ j → u i = v i → u j = v j → u = v

/-- If `n` is not a prime power, a code of length `n+1` over `n` symbols in which
distinct words agree at most once has at most `n^2 - 2` words. -/
def Result : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n →
    ∀ C : Finset (Fin (n+1) → Fin n), TwoDetermined n C → C.card + 2 ≤ n ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** `TwoDetermined` says two distinct words agree in at most one position, so the distance is at least n. `C.card + 2 ≤ n^2` is |C| ≤ n² − 2. The quantifiers (n ≥ 2, n not a prime power) and the length n+1 agree with the English. The "neither n² nor n² − 1" gloss is the same statement given |C| ≤ n². The "Why the hypothesis is needed" section (`reverse`) is extra and is not part of `Result`. I did not treat it as part of the claimed result.

**FROM_WILD.** This is a restatement.
- A code of length n+1 with n² words and distance n over n symbols is an affine plane in coordinates: words are points, and (position, symbol) pairs are lines in parallel classes. Adding the line at infinity gives a projective plane of order n. Excluding |C| = n² is therefore the Prime Power Conjecture translated through a textbook dictionary. The submission proves Result ⇒ Hypothesis itself, so nothing new is extracted.
- The only content beyond that is that n² − 1 words always extend to n². This is an unconditional counting argument that works for every n and uses no primality. Combining it with the conjecture gives "≤ n² − 2".
- The hypothesis enters only as "no plane of order n exists", a black box applied once per n. The same proof gives "no plane of order n ⇒ |C| ≤ n² − 2" for each n, and the conjecture merely supplies the list of n. Prime powers or finite-field arithmetic play no other role.
- For n = 6 and 10, and for the orders excluded by Bruck–Ryser, the bound is already unconditional by the same argument.
- In its favour, the hypothesis cannot be dropped. But that is because the result is equivalent to it, which the rules count as a restatement.

**NOVELTY.** I ran three searches, reading only result summaries and not the full papers.
- *Queries:* MDS code of length n+1 versus planes; codes with q^k − 1 words and extendability; and completion of deficiency-one, partial affine planes.
- *Known core:* The summaries state that a k = 2 MDS code has length n = q+1 exactly when an affine plane of order q exists. They also state that a length-maximal code of size q² with Singleton defect 0 exists if and only if an affine plane of order q exists. I could not tie each statement to one specific page. The relevant hits were:
  - https://ar5iv.arxiv.org/html/math/0507604 (Maximum Distance Separable Codes)
  - https://www.unb.ca/faculty-staff/directory/_resources/pdf/sase/alderson/mds-codes.pdf
  - https://arxiv.org/pdf/2604.03784 (Length-Maximal Codes with Given Singleton Defect)
- *Related:* https://arxiv.org/pdf/1411.5822 and https://arxiv.org/pdf/1504.06982 classify unrestricted MDS codes. https://arxiv.org/pdf/2505.23995 is a completion theorem for partial affine planes missing some lines. The present step is a missing-point analogue, and I did not check whether one implies the other.
- *Not located:* the exact conditional "|C| ≤ n² − 2 when n is not a prime power", or a citation for the n² − 1 extension step. NOT FOUND refers to that literal statement only. The substantive part, excluding n², is known up to dictionary, and the n² − 1 step is elementary and may well be folklore.

**Verdict:** not worth keeping. It is the conjecture in coding-theory notation plus an easy, hypothesis-free one-word extension lemma.
