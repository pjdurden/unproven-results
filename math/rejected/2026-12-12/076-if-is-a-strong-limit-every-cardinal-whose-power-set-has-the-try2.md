# If ℵ_ω is a strong limit, every cardinal whose power set has the size of ℵ_ω's lies in [ℵ_ω, ℵ_{ω₁})

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-every-cardinal-whose-power-set-has-the-try2.lean](076-if-is-a-strong-limit-every-cardinal-whose-power-set-has-the-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Let κ be any cardinal with 2^κ = 2^(ℵ_ω). Then ℵ_ω ≤ κ < ℵ_{ω₁}.

Put another way, the continuum function κ ↦ 2^κ never takes the value 2^(ℵ_ω) at or above ℵ_{ω₁}. So 2^(ℵ_{ω₁}) ≠ 2^(ℵ_ω), 2^(ℵ_{ω₁+n}) ≠ 2^(ℵ_ω) for every n, and 2^κ ≠ 2^(ℵ_ω) for every larger κ. At regular cardinals, ZFC limits the continuum function very little (Easton). Here a bound at one singular cardinal keeps the value 2^(ℵ_ω) from coming back anywhere at or above ℵ_{ω₁}.

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit. The Hypothesis then gives 2^(ℵ_ω) < ℵ_{ω₁}.
2. Lower bound. Suppose κ < ℵ_ω. Because ℵ_ω is a strong limit, 2^κ < ℵ_ω, so 2^(ℵ_ω) = 2^κ < ℵ_ω. This contradicts Cantor's theorem, which says ℵ_ω < 2^(ℵ_ω). So ℵ_ω ≤ κ.
3. Upper bound. Suppose ℵ_{ω₁} ≤ κ. By Cantor's theorem, κ < 2^κ = 2^(ℵ_ω). Step 1 then gives ℵ_{ω₁} ≤ κ < 2^(ℵ_ω) < ℵ_{ω₁}, a contradiction. So κ < ℵ_{ω₁}.

## Why the hypothesis is needed
Step 2 uses only the strong limit assumption. Step 3 is the real content, and it rests entirely on the bound 2^(ℵ_ω) < ℵ_{ω₁}. Without that bound, the best ZFC result is Shelah's 2^(ℵ_ω) < ℵ_{ω₄}. That leaves room for 2^(ℵ_ω) ≥ ℵ_{ω₁+1}. In that case nothing rules out a cardinal κ with ℵ_{ω₁} ≤ κ < 2^(ℵ_ω) and 2^κ = 2^(ℵ_ω), for example κ = ℵ_{ω₁}. Ruling out every such κ, as the Result does, is not known to follow from ZFC.

```lean
/-- If ℵ_ω is a strong limit cardinal, then any cardinal κ whose power set has the
same size as that of ℵ_ω satisfies ℵ_ω ≤ κ < ℵ_{ω₁}. In particular the continuum
function never returns to the value 2^(ℵ_ω) at or above ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ : Cardinal.{0},
      (2 : Cardinal.{0}) ^ κ = (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
        Cardinal.aleph.{0} Ordinal.omega0.{0} ≤ κ ∧
          κ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **Match.** The English statement says the same thing as the Lean Result: if ℵ_ω is a strong limit, then every κ with 2^κ = 2^(ℵ_ω) satisfies ℵ_ω ≤ κ < ℵ_{ω₁}. It claims nothing extra. The "put another way" remarks, such as 2^(ℵ_{ω₁+n}) ≠ 2^(ℵ_ω), are special cases of that statement. Using universe 0 and `(aleph 1).ord` for ω₁ is the standard encoding, so it adds no new assumption.

**From the wild part.** The Result does need the Hypothesis, but only as a one-line corollary of it plus Cantor's theorem. The upper bound is just κ < 2^κ = 2^(ℵ_ω) < ℵ_{ω₁}. The lower bound uses only the strong limit assumption and Cantor, so it is plain ZFC. The Result is strictly weaker than the Hypothesis: κ = ℵ_ω always qualifies, and ℵ_ω < ℵ_{ω₁} holds trivially, so nothing new is extracted. The claim that this bounds the continuum function everywhere above ℵ_{ω₁} is the Hypothesis restated with Cantor's κ < 2^κ attached. The only non-trivial input is the open bound itself, applied in one step. That is the trivial, near-restatement use the criteria count as NO. Without the Hypothesis, the known ZFC bound 2^(ℵ_ω) < ℵ_{ω₄} gives the same kind of statement with ℵ_{ω₄} in place of ℵ_{ω₁}, by the same one-line argument. This shows the content is entirely the Hypothesis.

**Novelty.** I ran one search on the strong limit ℵ_ω, the equation 2^κ = 2^(ℵ_ω) and the bound ℵ_{ω₁}. It found the open problem itself, Shelah's ℵ_{ω₄} bound, and Magidor/Shelah consistency results. Nothing states this particular corollary, presumably because it is too immediate to write down. So the status is NOT FOUND, but there is nothing novel worth keeping.

**Verdict:** discard. It is a cosmetic restatement of the Hypothesis.

Sources:
- [Power set at ℵ_ω: On a theorem of Woodin](https://arxiv.org/pdf/1601.04141)
- [On what I do not understand (Shelah)](https://arxiv.org/pdf/math/9906113)
- [Jech ch. 24, The singular cardinal problem](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/24-the_singular_cardinal_problem.pdf)
- [Consecutive singular cardinals and the continuum function](https://arxiv.org/pdf/1112.1890)
- [Pcf theory (Wikipedia)](https://en.wikipedia.org/wiki/Pcf_theory)
