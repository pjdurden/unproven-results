# Schanuel's conjecture implies Hermite–Lindemann, transcendence of logarithms of algebraic numbers, and transcendence of π

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-hermite-lindemann-transcendenc-try1.lean](002-schanuel-s-conjecture-implies-hermite-lindemann-transcendenc-try1.lean)

## Result
Assume Schanuel's conjecture. Then:
1. For every nonzero algebraic complex number α, the number e^α is transcendental.
2. For every algebraic complex number α other than 0 and 1, the principal logarithm log α is transcendental.
3. The real number π is transcendental over ℚ, so the circle cannot be squared.

## How it follows from the hypothesis
1. Take a nonzero complex number w. The one-element family (w) is linearly independent over ℚ.
2. Apply Schanuel's conjecture with n = 1. This gives an element f₀ of ℚ(w, e^w) that is algebraically independent over ℚ. A single algebraically independent element is transcendental.
3. Suppose w and e^w were both algebraic. The algebraic numbers form an intermediate field of ℂ/ℚ (the relative algebraic closure). That field would contain both generators, so it would contain all of ℚ(w, e^w), including f₀. This contradicts step 2. So if w is a nonzero algebraic number, e^w is transcendental. This is part 1.
4. Let α be algebraic with α ≠ 0 and α ≠ 1. Then w = log α is nonzero, because e^{log α} = α ≠ 1 = e^0. Also e^w = α is algebraic. If w were algebraic, step 3 would make α transcendental, which is false. So log α is transcendental. This is part 2.
5. Apply step 4 to α = -1, which is algebraic. So log(-1) = π·i is transcendental.
6. Suppose π were algebraic over ℚ as a real number. Then it would also be algebraic as a complex number. The number i is algebraic because it is a root of X² + 1. Algebraic numbers are closed under multiplication, so π·i would be algebraic. This contradicts step 5, so π is transcendental. This is part 3.

## Why the hypothesis is needed
Every part of the Result is a transcendence statement about exp, log or π. Mathlib proves none of them. It has no Hermite–Lindemann or Lindemann–Weierstrass theorem and no proof that π is transcendental. Without the hypothesis these are deep theorems with analytic proofs (auxiliary polynomials and integral estimates). Here all of the transcendence input comes from the n = 1 case of Schanuel's conjecture. The rest of the argument is algebra: the relative algebraic closure is a field, and exp and log are inverse to each other.

```lean
/-- Hermite–Lindemann, transcendence of logarithms of algebraic numbers, and
transcendence of `π`. -/
def Result : Prop :=
  (∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → Transcendental ℚ (Complex.exp α)) ∧
  (∀ α : ℂ, α ≠ 0 → α ≠ 1 → IsAlgebraic ℚ α → Transcendental ℚ (Complex.log α)) ∧
  Transcendental ℚ Real.pi
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The Lean `Result` and the English claim say the same thing. Lean's `Complex.log` is the principal logarithm, and `Transcendental ℚ Real.pi` is π's transcendence over ℚ. Nothing extra is claimed.

The problem is that the proof only uses the n = 1 case of Schanuel's conjecture. That case says: if w ≠ 0, then at least one of w and e^w is transcendental. This is exactly the Hermite–Lindemann theorem, proved in 1882. So the wild hypothesis is used only through a special case that is already a theorem.

All three parts of `Result` are classical:
- e^α transcendental: Hermite–Lindemann.
- log α transcendental: a standard corollary of Hermite–Lindemann.
- π transcendental: Lindemann, 1882, via α = πi, since e^{πi} = −1.

So `Result` follows from known mathematics. It is "not in Mathlib", not "conditional". The argument (n = 1 of Schanuel is Hermite–Lindemann, which gives π) is a textbook remark. Waldschmidt says the n = 1 case "is nothing else than the Hermite–Lindemann Theorem", and Wikipedia gives the same π argument. The real consequences of Schanuel, such as π+e, πe, or e and π being algebraically independent, are not touched. Not worth keeping.

One search: "Schanuel's conjecture n=1 case equivalent Hermite-Lindemann theorem consequence transcendence of pi". Sources:
- [Waldschmidt, Colloquium De Giorgi 2014](https://www.imj-prg.fr/~michel.waldschmidt/articles/pdf/SchanuelEnVI.pdf)
- [Variants of Schanuel's conjecture (arXiv 1801.08765)](https://arxiv.org/pdf/1801.08765)
- [Wikipedia: Schanuel's conjecture](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture)
- [Wikipedia: Lindemann–Weierstrass theorem](https://www.wikipedia.com/wiki/Lindemann%27s_theorem)
