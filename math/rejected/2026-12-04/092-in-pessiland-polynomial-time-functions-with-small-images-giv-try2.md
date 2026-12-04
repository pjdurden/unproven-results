# In Pessiland, polynomial-time functions with small images give up second preimages

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [092-in-pessiland-polynomial-time-functions-with-small-images-giv-try2.lean](092-in-pessiland-polynomial-time-functions-with-small-images-giv-try2.lean)

## Result
Take any polynomial-time function F on bit strings. There is a probabilistic polynomial-time algorithm A and a constant c such that, for infinitely many lengths n, the following holds. A is given 1^n and F(x) for a uniform x of length n. With probability at least

  1/n^c − |F({0,1}^n)| / 2^n

it returns a string x' with F(x') = F(x) and x' ≠ x. Here |F({0,1}^n)| is the number of distinct values F takes on strings of length n.

So take any function that shrinks its input enough for the image term to stay below the inverse polynomial, for example a map from n bits to at most n/2 bits. Then A finds a different preimage infinitely often. No such compressing function is second-preimage resistant, even when the attacker sees only the image.

## How it follows from the hypothesis
1. The second half of the hypothesis says there is no one-way function. Apply it to f(x) = F[x], which is polynomial time through F itself. Pushing the negation through `IsOneWay` gives an inverter A, a polynomial q and an exponent c. For infinitely many n, Pr[F(A(1^n, F(x), r)) = F(x)] ≥ 1/n^c.
2. Split the success event into two cases: the returned preimage differs from x, or A returned exactly x. So Pr[success] ≤ Pr[success and A ≠ x] + Pr[A returns x] (`prob_le_add`, proved by counting with finsets).
3. Counting step (`card_eq_le`). Write the random string as z = x ++ r, where |x| = n and |r| = q(n) (`take_ofFn_add`, `drop_ofFn_add`, `ofFn_split`). On the event "A returns x", the pair (F(x), r) determines x, because x = A(1^n, F(x), r). So the pair also determines z. This gives an injection from the event into F({0,1}^n) × {0,1}^{q(n)}, so the event has at most |F({0,1}^n)| · 2^{q(n)} seeds.
4. Dividing by 2^{n+q(n)} gives Pr[A returns x] ≤ |F({0,1}^n)| / 2^n (`prob_eq_le`). Steps 1 and 2 plus linear arithmetic then give the bound at the same infinitely many n.

## Why the hypothesis is needed
Suppose a one-way function g exists. Then F(x) = g(first half of x) is polynomial time and still one-way, and its image on length n has at most about 2^{n/2} values. Any algorithm that finds preimages of F, including different ones, succeeds only with negligible probability. The bound 1/n^c − 2^{-n/2+O(1)} is not negligible, so Result fails. The result therefore cannot hold in Minicrypt or Cryptomania; it depends on the "no cryptography" half of Pessiland. The proof uses only that half, and the average-case hardness of NP plays no role in this statement. The main content is the counting step. It turns any weak inverter into a second-preimage finder, and the only loss is the image fraction.

```lean
/-- Number of distinct values `f` takes on bit strings of length `n`. -/
def imageSize (f : List Bool → List Bool) (n : ℕ) : ℕ :=
  Nat.card (Set.range (fun s : Fin n → Bool => f (List.ofFn s)))

/-- Every polynomial-time `F` admits a probabilistic polynomial-time algorithm that, given
`1^n` and `F x` for uniform `x` of length `n`, outputs a preimage different from `x` with
probability at least `1/n^c - imageSize/2^n`, for infinitely many `n`. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c - (imageSize (fun x => F [x]) n : ℝ) / 2 ^ n ≤
          prob (n + q.eval n) (fun z =>
            F [A [unary n, F [z.take n], z.drop n]] = F [z.take n] ∧
            A [unary n, F [z.take n], z.drop n] ≠ z.take n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On 1 (MATCH).** The English matches Result. It quantifies over every poly-time F. It gives a PPT A, a polynomial q and a constant c. For infinitely many n ≥ 1, A gets only 1^n and F[x], plus fresh coins, and returns some x' with F[x'] = F[x] and x' ≠ x. The success probability is at least 1/n^c − |F({0,1}^n)|/2^n, where the image size is that of x ↦ F[x]. The note about functions that shrink n bits to n/2 bits is a correct consequence, since the image term is at most about 2^{-n/2+1}. "No such compressing function is second-preimage resistant" says "such", so it is limited to functions that compress enough. It does not cover all compressing functions, which is how it should be read.

**On 2 (FROM_WILD).** The answer is NO, for these reasons:
- **The wild part is never used.** The claim in Pessiland is the combination: NP is hard on average and one-way functions do not exist. The proof uses only the ¬OWF conjunct, and NPHardOnAverage does nothing. The writeup admits this.
- **What remains is a textbook result.** "No OWF ⇒ every poly-time function can be weakly inverted infinitely often" is just the definition negated. The counting step (Pr[A returns exactly x] ≤ |image|/2^n) is the standard argument that a compressing second-preimage-resistant function is one-way. Rogaway–Shrimpton call this the "Sec ⇒ Pre" implication, and its strength depends on how much the function compresses. Katz–Lindell has the same reduction (collision/second-preimage resistance ⇒ one-wayness for compressing functions).
- **So Result is a contrapositive.** It reads "compressing SPR ⇒ OWF" backwards and applies it to one conjunct of the hypothesis. It would hold just as well in Heuristica or Algorithmica, so it says nothing particular to Pessiland. The "Why the hypothesis is needed" section only shows that ¬OWF is needed, which is the known equivalence.

**On 3 (NOVELTY).** I searched "second preimage resistant compressing function implies one-way function proof counting image size". The closest match is Rogaway & Shrimpton (FSE 2004), "Cryptographic Hash-Function Basics", which sets out the Sec ⇒ Pre implications and states the bound in terms of compression. Related work: Andreeva–Neven–Preneel–Shrimpton (ASIACRYPT 2007) on implications and separations between these notions. The search didn't find this exact quantitative statement, but it is a direct transcription of folklore.

**Verdict.** Not worth keeping. The formalization is correct, but mathematically it is a known textbook lemma with the Pessiland label attached for decoration.

Sources:
- [Rogaway & Shrimpton, FSE 2004 (IACR archive)](https://www.iacr.org/archive/fse2004/30170373/30170373.pdf)
- [Rogaway, hash basics (UC Davis)](https://seclab.cs.ucdavis.edu/papers/Rogaway/hash.pdf)
- [Andreeva et al., ASIACRYPT 2007](https://iacr.org/archive/asiacrypt2007/48330128/48330128.pdf)
- [Bouillaguet & Fouque, generic second preimage](https://www.di.ens.fr/~fouque/pub/ipl11.pdf)
- [One-way compression function (Wikipedia)](https://en.wikipedia.org/wiki/One-way_compression_function)
