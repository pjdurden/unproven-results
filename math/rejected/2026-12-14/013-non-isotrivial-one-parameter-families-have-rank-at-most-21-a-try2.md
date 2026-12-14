# Non-isotrivial one-parameter families have rank at most 21 at all but finitely many rational parameters

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [013-non-isotrivial-one-parameter-families-have-rank-at-most-21-a-try2.lean](013-non-isotrivial-one-parameter-families-have-rank-at-most-21-a-try2.lean)

## Result
Take any one-parameter family of Weierstrass curves over ℚ whose coefficients a₁, a₂, a₃, a₄, a₆ are polynomials in t. Assume the family is non-isotrivial, meaning its j-invariant is not constant. Equivalently, c₄(t)³ is not a constant multiple of Δ(t) in ℚ[t]. Then only finitely many t ∈ ℚ make the specialized curve W_t an elliptic curve with Mordell–Weil rank greater than 21.

This applies to every polynomial family, so it constrains every non-isotrivial elliptic surface over ℚ(t) built this way. Silverman's specialization theorem is a separate published result, not assumed and not formalized here. If you combine it with this Result, the Mordell–Weil rank over ℚ(t) of any such non-isotrivial family is at most 21. Known families have generic rank 18 or more.

## How it follows from the hypothesis
1. Take the finite set S given by the hypothesis. Let t be a parameter where W_t is elliptic and has rank greater than 21. The hypothesis then gives E ∈ S and a change of variables φ with W_t = φ • E.
2. A change of variables scales the invariants: c₄(φ•E) = u⁻⁴ c₄(E) and Δ(φ•E) = u⁻¹² Δ(E). Specialization commutes with taking c₄ and Δ, so c₄(W_t) = c₄(t) and Δ(W_t) = Δ(t). Together these give the identity Δ(E)·c₄(t)³ − c₄(E)³·Δ(t) = 0. So t is a root of the polynomial Q_E = Δ(E)·c₄³ − c₄(E)³·Δ in ℚ[t].
3. W_t is elliptic, so Δ(W_t) is a unit. Since Δ(W_t) = u⁻¹²Δ(E), this forces Δ(E) ≠ 0.
4. When Δ(E) ≠ 0, Q_E is a nonzero polynomial. If Q_E were zero, then c₄³ = (c₄(E)³/Δ(E))·Δ in ℚ[t], which contradicts non-isotriviality.
5. So every bad parameter lies in the union, over E ∈ S with Δ(E) ≠ 0, of the root sets of the nonzero polynomials Q_E. This is a finite union of finite sets.

## Why the hypothesis is needed
Without the hypothesis, nothing prevents a non-isotrivial family from having rank above 21 at infinitely many specializations. A family over ℚ(t) of generic rank 22 or more would do exactly that, since by Silverman's theorem rank does not drop under specialization at almost all t. No such family is known, but nothing proven rules one out. Unconditionally, the Result would be a new uniform statement about the ranks of all non-isotrivial elliptic surfaces over ℚ, and that is open. The hypothesis supplies the finiteness. The rest of the argument turns the finitely many isomorphism classes into finitely many polynomial roots, using the non-constancy of j along the family.

```lean
/-- In every non-isotrivial one-parameter polynomial family `W_t` of Weierstrass curves over `ℚ`
(that is, `c₄(t)³` is not a constant multiple of `Δ(t)`, equivalently the j-invariant is
non-constant), only finitely many rational parameters `t` give an elliptic curve of
Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  ∀ W : WeierstrassCurve (Polynomial ℚ),
    (∀ j₀ : ℚ, W.c₄ ^ 3 ≠ Polynomial.C j₀ * W.Δ) →
      {t : ℚ | (W.map (Polynomial.evalRingHom t)).IsElliptic ∧
        (21 : Cardinal) < mwRank (W.map (Polynomial.evalRingHom t))}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. MATCH: YES.** The English statement matches the Lean `Result`:
- For every polynomial family over ℚ[t] whose c₄³ is not a constant times Δ (so j is not constant), the set of t ∈ ℚ where W_t is elliptic and has rank > 21 is finite.
- `mwRank` takes the ℤ-rank of the full point group as a Cardinal, which is the standard reading of rank.
- The English also mentions that combining this with Silverman would bound the rank over ℚ(t) by 21. That sentence clearly says it is not formalized, and the inference is correct: generic rank r means rank ≥ r on all but finitely many fibers. So it is commentary, not an extra claim.

**2. FROM_WILD: NO.** The Result is just the hypothesis restricted to one family, so it counts as a special case or weakening:
- The hypothesis gives finitely many ℚ-isomorphism classes of curves with rank > 21. Those classes have finitely many j-invariants.
- If j(t) = c₄(t)³/Δ(t) is not constant, each j-value comes from only finitely many t.
- That two-line step is the entire bridge. Steps 2–5 of the writeup just spell out "j(t) = j₀ has finitely many roots."
- All the content is in the wild hypothesis. The Result is strictly weaker: it says nothing about isotrivial families, and nothing about curves that don't sit in a polynomial family with non-constant j.
- Being unproven on its own doesn't make it new. It is the hypothesis viewed through one family, with no idea added.
- The one possibly interesting consequence, that rank over ℚ(t) is at most 21, needs Silverman and is not formalized. It is also a well-known heuristic consequence: Park, Poonen, Voight and Wood point out that high-rank constructions come from parametric families and that their model would need refining to predict ranks in families.

**3. NOVELTY: NOT FOUND.** I found no paper that states this exact "family" corollary. It is a folklore-level step, and the literature does discuss what the heuristic means for families (PPVW Remark 1.1.3 and the surrounding discussion). Searched: "Park Poonen Voight Wood heuristic rank elliptic curves over Q(t) non-isotrivial families specialization rank at most 21 finitely many". Nothing proves or states the specialization version.

**Verdict:** not worth keeping. It is a weaker restatement of the hypothesis behind a trivial argument about j-values.

Sources:
- [arXiv 1602.01431 (PPVW)](https://arxiv.org/abs/1602.01431)
- [ar5iv version](https://ar5iv.arxiv.org/html/1602.01431)
- [Poonen ICM 2018](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [JEMS publication](https://ems.press/journals/jems/articles/16228?na)
