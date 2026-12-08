# Schanuel's conjecture implies that log log 2 is transcendental

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [002-schanuel-s-conjecture-implies-that-log-log-2-is-transcendent-try2.lean](002-schanuel-s-conjecture-implies-that-log-log-2-is-transcendent-try2.lean)

## Result
The real number log(log 2) is transcendental over ℚ. No unconditional proof of this is known. It is not even known whether log log 2 is irrational.

## How it follows from the hypothesis
1. Set L = log 2 and β = log(log 2). Since 0 < log 2 < 1, both L and β are real and nonzero. Also e^L = 2 and e^β = L.
2. Lemma `adjoin_le_alg`: suppose every element of a set S ⊆ ℂ is algebraic over a subfield T. Then every element of ℚ(S) is algebraic over T.
3. Lemma `trdeg_T_le`: for any complex t, ℚ(t) has transcendence degree at most 1 over ℚ.
   - If t is algebraic, the degree is 0 (lemma `trdeg_T_zero`).
   - Otherwise {t} is a transcendence basis. Every x in ℚ(t) satisfies b·x = a for some a, b in ℚ[t] with b ≠ 0. This uses the intermediate field `fracField` made of such fractions. So x is a root of the nonzero linear polynomial bX − a over ℚ[t].
4. Lemma `card_le_trdeg`: suppose n elements are algebraically independent over ℚ and each one is algebraic over a subfield T. Then n ≤ trdeg(T/ℚ). The proof applies the tower law to the relative algebraic closure of T in ℂ. That closure has transcendence degree 0 over T.
5. Suppose β were algebraic. First, L must be transcendental. To see this, suppose L were also algebraic. The hypothesis with n = 1 and z = (L) gives an element of ℚ(L, 2) that is algebraically independent over ℚ. That element is algebraic over ℚ(L), which has transcendence degree 0, and this contradicts step 4. So L is transcendental. Since β ≠ 0, the pair (L, β) is then linearly independent over ℚ. Otherwise L would be a rational multiple of the algebraic number β.
6. Apply the hypothesis with n = 2 and z = (L, β). The generators L, β, e^L = 2 and e^β = L are all algebraic over ℚ(L). By steps 2, 3 and 4, 2 ≤ trdeg ℚ(L) ≤ 1, which is a contradiction. So β is transcendental.

## Why the hypothesis is needed
Hermite-Lindemann and Baker's theorem cannot be applied to log log 2. Both need e^β to be algebraic, and e^β = log 2 is not known to be algebraic. The argument instead uses Schanuel's dimension count in a case where the generators collapse. The number log 2 appears both as z₁ and as e^{z₂}, so the generated field has transcendence degree at most 1, while the hypothesis requires at least 2. No unconditional result about log log 2 is known.

```lean
/-- `log (log 2)` is transcendental over `ℚ`. -/
def Result : Prop :=
  Transcendental ℚ ((Real.log (Real.log 2) : ℝ) : ℂ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** Result says that ((log(log 2) : ℝ) : ℂ) is transcendental over ℚ. That is exactly the English claim. The surrounding remarks ("not known to be irrational", "no unconditional proof is known") are commentary on the literature, not part of the theorem, and they agree with Waldschmidt.
- **From the wild part.** The proof makes real use of Schanuel. It needs the n = 1 case to show log 2 is transcendental. That fact is also known unconditionally from Hermite–Lindemann, so this use alone would be minor. The decisive step is the n = 2 case with (log 2, log log 2), where the generators collapse into ℚ(log 2). Nothing known unconditionally gives this: Hermite–Lindemann and Baker both need e^β = log 2 to be algebraic. So the hypothesis is not used only decoratively, and the result does not follow from known mathematics.
- **Novelty.** The implication is already in the literature. Marques and Sondow (arXiv:1010.6216) show that under Schanuel's conjecture, log log 2 is in an algebraically independent set {e, π, log 2, log log 2, …}, so it is transcendental. ProofWiki has the matching linear-independence lemma for ln ln 2 and ln 2. Waldschmidt lists log log 2 as expected to be transcendental, with not even irrationality known. Schanuel ⇒ log log 2 transcendental is a standard exercise-level consequence. The Lean formalization is correct, but it adds nothing new mathematically. It is worth keeping only as a formalization artifact, not as a new conditional result.
- **Searches:** "Schanuel's conjecture implies log log 2 transcendental".
- **Sources:**
  - [Marques–Sondow, arXiv 1010.6216](https://arxiv.org/pdf/1010.6216)
  - [ar5iv version](https://ar5iv.labs.arxiv.org/html/1010.6216)
  - [ProofWiki lemma](https://proofwiki.org/wiki/Schanuel%27s_Conjecture_Implies_Transcendence_of_2_to_the_power_of_Euler%27s_Number/Lemma)
  - [Waldschmidt, Colloquium De Giorgi 2014](https://webusers.imj-prg.fr/%7Emichel.waldschmidt/articles/pdf/ColloquiumDeGiorgiSchanuelConjecture2014.pdf)
