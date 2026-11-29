# Schanuel implies that ℚ(i, e, π, log r) has transcendence degree at least 3 for every positive rational r ≠ 1

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [002-schanuel-implies-that-i-e-log-r-has-transcendence-degree-at-try2.lean](002-schanuel-implies-that-i-e-log-r-has-transcendence-degree-at-try2.lean)

## Result

Take any positive rational number r ≠ 1. The field ℚ(i, e, π, log r) inside ℂ then has transcendence degree at least 3 over ℚ. The field has four generators and i is algebraic, so the degree is exactly 3. Equivalently, e, π and log r are algebraically independent over ℚ. For example, no nonzero rational polynomial vanishes at (e, π, log 2). Without the conjecture this is open. It is not even known whether e and π are algebraically independent.

## How it follows from the hypothesis

1. **Rationals are algebraic** (`isAlg_rat`). A rational number q, viewed in ℂ, is algebraic over ℚ.
2. **First use of the hypothesis, with n = 1** (`transc_of_hyp`). Let w ≠ 0 be a complex number with e^w algebraic. The one-element family (w) is ℚ-linearly independent. So the hypothesis gives an element f₀ of ℚ(w, e^w) that is algebraically independent, which means transcendental. Suppose w were algebraic. Then both generators would be algebraic, so every element of ℚ(w, e^w) would be algebraic over ℚ. That includes f₀ (pushed into ℂ by the inclusion map), which is a contradiction. So w is transcendental.
3. **log r is transcendental.** Since r > 0 and r ≠ 1, log r ≠ 0. Also e^{log r} = r is rational, hence algebraic. So step 2 applies, and log r is transcendental. In particular it is irrational.
4. **1, log r and πi are linearly independent over ℚ.** Suppose a + b·log r + c·πi = 0 with a, b, c rational.
   - The imaginary part gives c·π = 0, so c = 0.
   - The real part gives a + b·log r = 0. If b ≠ 0, then log r = −a/b would be rational, which contradicts step 3. So b = 0, and then a = 0.
5. **Second use of the hypothesis, with n = 3 and z = (1, log r, πi).** The hypothesis gives three algebraically independent numbers in ℚ(1, log r, πi, e, r, e^{πi}).
6. **That field sits inside ℚ(i, e, π, log r).**
   - 1 and r are rational.
   - log r, e, π and i are generators.
   - πi is the product of π and i.
   - e^{log r} = r, and e^{πi} = −1.
7. **Conclusion.** The three numbers lie in K = ℚ(i, e, π, log r), and they stay algebraically independent when viewed as elements of K, because the inclusion of K into ℂ is injective. So the transcendence degree of K is at least #Fin 3 = 3.

## Why the hypothesis is needed

The hypothesis is used twice. The first use makes log r irrational, which step 4 needs for the linear independence. The second use supplies the transcendence degree. Without Schanuel's conjecture, nobody knows whether e and π are algebraically independent, and the same is true for e, π and log 2. So the Result cannot be proved from current knowledge. Hermite–Lindemann, Lindemann–Weierstrass, Baker and Nesterenko do not cover any triple that mixes e, π and a logarithm. Lindemann–Weierstrass in particular needs algebraic exponents, and log r and πi are transcendental.

```lean
/-- The field `ℚ(i, e, π, log r)` inside `ℂ`, for a rational number `r`. -/
def piField (r : ℚ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ({Complex.I, Complex.exp 1, (Real.pi : ℂ), ((Real.log (r : ℝ) : ℝ) : ℂ)} : Set ℂ)

/-- For every positive rational `r ≠ 1`, the field `ℚ(i, e, π, log r)` has transcendence
degree at least `3` over `ℚ`; equivalently `e`, `π`, `log r` are algebraically independent. -/
def Result : Prop :=
  ∀ r : ℚ, 0 < r → r ≠ 1 → (3 : Cardinal) ≤ Algebra.trdeg ℚ (piField r)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline says "trdeg ℚ(i, e, π, log r) ≥ 3 for every positive rational r ≠ 1". `Result` says exactly that: `3 ≤ Algebra.trdeg ℚ (piField r)` for all `r : ℚ` with `0 < r` and `r ≠ 1`. The body adds two things. One is "exactly 3", which is true because the field has 4 generators and i is algebraic. The other is "equivalently e, π, log r are algebraically independent", which holds for the same reason. Neither changes what is claimed, so it matches.
- **FROM_WILD.** This is a one-shot special case of Schanuel's conjecture. The proof picks z = (1, log r, πi). It also uses the n = 1 case to get log r ∉ ℚ, but that is unnecessary: log r is already known to be transcendental by Hermite–Lindemann, since e^{log r} = r is algebraic. The rest is bookkeeping: e^{πi} = −1, e^{log r} = r, and i is algebraic. The Result is still open without the conjecture, so the hypothesis does real work. But the derivation is a direct instantiation with nothing beyond plugging in values. The textbook version is z = (1, iπ), which gives "e and π are algebraically independent" (Wikipedia). Adding log r as a third coordinate is the routine n = 3 version of that same argument. Under the stated criteria (a special case, used only by instantiation), the answer is NO.
- **NOVELTY.** Wikipedia gives the z₁ = 1, z₂ = iπ argument for e and π explicitly. The Marques–Sondow paper (arXiv 1010.6216) and Waldschmidt's survey slides treat these consequences routinely: e and π independent, transcendence of log 2, the n = 2 example with log 2 and 2^{log 2}. I found no source that states the exact triple (e, π, log r). Still, it is a folklore one-line consequence of a standard argument, not a new result, so I rate it KNOWN.
- **Verdict:** not worth keeping. It is a correct but routine corollary.
- **Searches:** "Schanuel's conjecture implies e, π, log 2 algebraically independent", plus a fetch of the Wikipedia article.

Sources:
- [Schanuel's conjecture – Wikipedia](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture)
- [Marques–Sondow, arXiv 1010.6216](https://web3.arxiv.org/pdf/1010.6216)
- [Waldschmidt, Schanuel's conjecture colloquium slides](https://webusers.imj-prg.fr/%7Emichel.waldschmidt/articles/pdf/ColloquiumDeGiorgiSchanuelConjecture2014.pdf)
- [AWS 2008 Project, arXiv 0804.3550](https://ar5iv.arxiv.org/html/0804.3550)
