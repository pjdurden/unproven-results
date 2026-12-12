# Schanuel's conjecture implies that e + π and e·π are both irrational

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-that-e-and-e-are-both-irration-try1.lean](002-schanuel-s-conjecture-implies-that-e-and-e-are-both-irration-try1.lean)

## Result

If Schanuel's conjecture holds, then e + π and e·π are both irrational. Whether either number is irrational is a well-known open problem.

## How it follows from the hypothesis

1. **`lin_one_piI`.** The numbers 1 and πi are linearly independent over ℚ. Take real and imaginary parts of s·1 + t·πi = 0. This gives s = 0 and t·π = 0, so t = 0.
2. **Applying the hypothesis.** Apply the hypothesis with n = 2 and z = (1, πi). The field K = ℚ(1, πi, e, e^{πi}) = ℚ(πi, e) then contains two elements f₀ and f₁ that are algebraically independent over ℚ.
3. **`no_quad`.** Suppose πi is a root of c₂X² + c₀ with c₂ ≠ 0, where c₂ and c₀ lie in the ring ℚ[e].
   - `alg_quad`: then πi is algebraic over ℚ[e]. The polynomial is nonzero: evaluating it at 0 and at 1 recovers c₀ and c₂ + c₀.
   - `alg_of_mem`: 1, e and e^{πi} = −1 lie in ℚ[e], so they are algebraic over it too. So every generator of K is algebraic over ℚ[e].
4. **`kstep`.** Every element of K is algebraic over ℚ[e].
   - Each element of K is a quotient P/Q, where P and Q lie in the ring W generated over ℚ[e] by the generators.
   - `alg_div`: P/Q is algebraic over W, using the polynomial Q·X − P.
   - W is algebraic over ℚ[e] because its generators are. `alg_restrict` (transitivity of algebraicity) then brings this down to ℚ[e].
5. **`exch`, the exchange step.** Let a be transcendental over ℚ and algebraic over ℚ[x]. Then x is algebraic over ℚ[a].
   - Otherwise (x, a) would be algebraically independent (`opt_iff`).
   - Swapping the two entries, a would then be transcendental over ℚ[x], a contradiction.
6. **`alg_trans`, transitivity.** If x is algebraic over ℚ[a] and b is algebraic over ℚ[x], then b is algebraic over ℚ[a].
   - `alg_mono`: b is algebraic over ℚ[a][x].
   - That ring is algebraic over ℚ[a], and `alg_restrict` finishes.
7. **`no_two_indep`.** Two algebraically independent numbers cannot both be algebraic over ℚ[x].
   - Steps 5 and 6 would make f₁ algebraic over ℚ[f₀].
   - But independence makes f₁ transcendental over ℚ[f₀] (`opt_iff`).
   - Together with steps 2 to 4, this gives the contradiction in `no_quad`.
8. **`main`.**
   - If e + π = q with q rational, then π = q − e, so (πi)² + (q − e)² = 0.
   - If e·π = q, then e²(πi)² + q² = 0, and e² ≠ 0.
   - Either equation is a quadratic as in step 3, so step 7 rules out both.

## Why the hypothesis is needed

It is unknown whether e + π or e·π is irrational, let alone transcendental. The only unconditional fact is that they cannot both be algebraic. Known transcendence methods say nothing about either number on its own. In the argument above, Schanuel's conjecture is the only source of a second independent transcendental in ℚ(πi, e). Everything else is field theory: a field whose generators are all algebraic over ℚ(e) has transcendence degree at most 1.

```lean
/-- `e + π` and `e · π` are both irrational. -/
def Result : Prop :=
  Irrational (Real.exp 1 + Real.pi) ∧ Irrational (Real.exp 1 * Real.pi)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim matches Result exactly: e+π and e·π are both irrational. It claims nothing more.
- **From the wild part:** The proof genuinely uses Schanuel, applied to (1, πi). Without it, nobody knows whether e+π or eπ is irrational; the only unconditional fact is that they cannot both be algebraic. The hypothesis is not just restated, and the result does not follow from known mathematics or from the modelling.
- **Novelty ,  this is a textbook corollary and is weaker than what is already known.** The standard derivation applies Schanuel to (1, πi), gets that e and π are algebraically independent, and concludes that e+π and eπ are *transcendental*. The submission proves only irrationality, which is strictly weaker, by the same route. The step "e, π algebraically independent" is even listed in the hypothesis's own "If true" line.
  - Waldschmidt, "Some consequences of Schanuel's Conjecture" (arXiv:0804.3550) states it nearly word for word: "take α1 = 1 and α2 = πi … π and e are also algebraically independent. In particular, π + e and πe are transcendental."
  - ProofWiki has a dedicated page for the eπ case.
- **Verdict:** Correct, but it adds nothing. It is a weakened restatement of a well-known consequence. Not worth keeping.

Searches: "Schanuel's conjecture implies e and pi algebraically independent e+pi transcendental"

Sources:
- [Some consequences of Schanuel's Conjecture (arXiv:0804.3550)](https://arxiv.org/abs/0804.3550v1)
- [Schanuel's conjecture – Wikipedia](https://www.wikipedia.org/wiki/Schanuel%27s_conjecture)
- [ProofWiki: Schanuel's Conjecture Implies Transcendence of Pi by Euler's Number](https://proofwiki.org/wiki/Schanuel%27s_Conjecture_Implies_Transcendence_of_Pi_by_Euler%27s_Number)
- [MathWorld: Schanuel's Conjecture](https://mathworld.wolfram.com/SchanuelsConjecture.html)
