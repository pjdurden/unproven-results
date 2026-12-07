# Every closed-universe overlap is real and saturates the Cauchy-Schwarz bound

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [022-every-closed-universe-overlap-is-real-and-saturates-the-cauc-try1.lean](022-every-closed-universe-overlap-is-real-and-saturates-the-cauc-try1.lean)

## Result
Take any world that satisfies the hypothesis and any two path-integral preparations `a` and `b`. Their nonperturbative overlap `G a b` has zero imaginary part. Its square also equals the product of the two norms: `(Re G a b)^2 = Re G a a * Re G b b`. So every overlap is plus or minus `sqrt(G a a * G b b)`. Any two preparations point exactly the same way or exactly opposite ways, and no relative phase survives. In particular, no interference experiment between two preparations of a closed universe can detect a relative phase.

## How it follows from the hypothesis
1. Lemma: a 2x2 matrix over a field with rank at most 1 has determinant 0. If the determinant were nonzero, the matrix would be invertible and its rank would be 2.
2. Apply the hypothesis to the family `![a, b]`. The complex Gram matrix has rank at most 1, so `G a a * G b b - G a b * G b a = 0`. The real Gram matrix also has rank at most 1, so `Re G a a * Re G b b - Re G a b * Re G b a = 0`.
3. Positive semidefiniteness makes the Gram matrix Hermitian. So `G b a = conj (G a b)`, and the diagonal entries `G a a` and `G b b` have zero imaginary part.
4. Take the real part of the complex identity from step 2 and substitute the relations from step 3. This gives `Re G a a * Re G b b = (Re G a b)^2 + (Im G a b)^2`. The real identity gives `Re G a a * Re G b b = (Re G a b)^2`. Subtracting one from the other gives `(Im G a b)^2 = 0`, so `Im G a b = 0`.
5. The real identity, together with `Re G b a = Re G a b`, is exactly Cauchy-Schwarz with equality: `(Re G a b)^2 = Re G a a * Re G b b`.

## Why the hypothesis is needed
Positive semidefiniteness alone allows complex overlaps, and so does a Hilbert space that is one-dimensional over the complex numbers. Take the world whose nonperturbative kernel comes from the feature vectors `1` for state 0 and `i` for every other state. Its Gram matrices are positive semidefinite and have complex rank 1. But `G 0 1 = 1 * conj i = -i`, whose imaginary part is `-1`, so the Result fails there.

Two clauses of the hypothesis do the work. The reality clause (iii) is what removes this phase. The complex-rank clause (ii) is what turns the real-rank condition into the statement that the imaginary part vanishes.

```lean
/-- Every nonperturbative overlap of two prepared closed-universe states is real and
  saturates Cauchy-Schwarz: the states are pairwise aligned or anti-aligned. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b).im = 0 ∧ (w.G a b).re ^ 2 = (w.G a a).re * (w.G b b).re
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The main English claim matches `Result`: Im G(a,b) = 0 and (Re G(a,b))² = Re G(a,a)·Re G(b,b). That gives G(a,b) = ±√(G(a,a)·G(b,b)), and the states are aligned or anti-aligned. But the English also says "no interference experiment between two preparations of a closed universe can detect a relative phase." That is a physics claim about operations and measurements. `Result` only states facts about kernel entries, and no measurement model is formalised. So the English claims more than the Lean does. The "point exactly the same way" wording also hides a degenerate case: if G(a,a) = 0 the conclusion holds trivially, and nothing is "aligned" in any meaningful sense.
- **FROM_WILD.** The Result is clause (iii) restated, not something derived from the wild part. Clause (iii) says every real Gram matrix has rank at most 1. Applying it to the 2×2 family `![a,b]` gives the real determinant identity, which is the Cauchy-Schwarz equality. Clause (ii) plus the Hermiticity that `G_psd` gives then forces Im G(a,b) = 0. That step is undergraduate linear algebra: if a Hermitian PSD kernel has complex rank ≤ 1 and real-part rank ≤ 1, its entries are real up to sign. "One-dimensional and real" just means "overlaps are real multiples of one state," so this is a definitional unpacking of the hypothesis's own encoding. No gravitational, path-integral or observer content is used. Only the modelling choice of what "real" means does any work. The `notAlways` witness only shows that clause (iii) is load-bearing, which is expected when the Result restates it.
- **NOVELTY.** The Harlow–Usatyuk–Zhao paper (arXiv:2501.02359, JHEP 02 (2026) 108) states that the closed-universe Hilbert space is "one-dimensional and real." Real overlaps that saturate Cauchy-Schwarz are the immediate meaning of that phrase, not a new consequence. One search was run: "Harlow Usatyuk Zhao closed universe Hilbert space one-dimensional real overlaps".
- **Verdict:** not worth keeping. It is a tautological repackaging of the hypothesis's definition, and the English overreaches on interference experiments.

Sources:
- [arXiv:2501.02359 v2](https://arxiv.org/html/2501.02359v2)
- [JHEP 02 (2026) 108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Quanta Magazine coverage](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
- [arXiv:2503.09681, On observers in holographic maps](https://arxiv.org/html/2503.09681v1)
