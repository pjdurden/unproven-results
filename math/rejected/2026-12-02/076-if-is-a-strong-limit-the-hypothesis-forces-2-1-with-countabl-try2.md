# If ℵ_ω is a strong limit, the ℵ_{ω₁} hypothesis forces 2^ℵ_ω = ℵ_{γ+1} with γ countable

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-the-hypothesis-forces-2-1-with-countabl-try2.lean](076-if-is-a-strong-limit-the-hypothesis-forces-2-1-with-countabl-try2.lean)

## Result
Suppose ℵ_ω is a strong limit. Then 2^(ℵ_ω) = ℵ_{γ+1} for some ordinal γ with ω ≤ γ < ω₁. In other words, the power set of ℵ_ω has the size of a successor cardinal, so that cardinal is regular. Its aleph index is a countable successor ordinal.

## How it follows from the hypothesis
1. **König step.** Let c = 2^ℵ_ω. Mathlib's `lt_power_cof_ord` gives c < c^cf(c). Suppose cf(c) ≤ ℵ_ω. Then c^cf(c) ≤ c^ℵ_ω = 2^(ℵ_ω·ℵ_ω) = 2^ℵ_ω = c, which is a contradiction. So ℵ_ω < cf(2^ℵ_ω). This step holds in ZFC and does not use the hypothesis.
2. Since c ≥ ℵ₀, c = ℵ_β for some ordinal β (`mem_range_aleph_iff`).
3. **Using the hypothesis.** From ℵ_β < ℵ_{ω₁} we get β < ω₁, so β is countable. Cantor gives ℵ_ω < 2^ℵ_ω, so ω < β.
4. Split on the form of β:
   - β = 0 is impossible, because ω < β.
   - If β is a limit ordinal, then cf(ℵ_β) = cf(ω_β) = cf(β) ≤ |β| < ℵ₁ ≤ ℵ_ω. This contradicts step 1.
5. So β = succ γ = γ + 1. From ω < γ + 1 we get ω ≤ γ. From γ < β < ω₁ we get γ < ω₁.

## Why the hypothesis is needed
Without the hypothesis, all that is known about the index β is that β > ω. Neither Mathlib nor elementary cardinal arithmetic keeps β below ω₁. If β is unbounded, it could be a limit ordinal of uncountable cofinality, and König's theorem does not rule that out. Step 4 works only because the hypothesis makes β countable. Every countable limit ordinal has cofinality ω, and König excludes cofinality ω. So the hypothesis does two jobs: it makes the index countable, and that lets König force the index to be a successor.

Shelah's proven bound ℵ_{ω₄} together with König would also give the successor part. That bound is not in Mathlib. Even with that bound, ZFC is not known to make the index countable, because that is the open ℵ_{ω₁} problem itself.

```lean
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a successor cardinal ℵ_{γ+1}
whose index γ is a countable ordinal with ω ≤ γ. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ γ : Ordinal.{0}, Ordinal.omega0.{0} ≤ γ ∧ γ < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Cardinal.aleph.{0} (γ + 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English "Result" section says what the Lean `Result` says: assuming ℵ_ω is a strong limit, 2^ℵ_ω = ℵ_{γ+1} for some γ with ω ≤ γ < ω₁. The English adds that the cardinal is regular and that its index γ+1 is a countable successor. Under AC, both follow directly from the statement. The title ("the ℵ_{ω₁} hypothesis forces…") describes how the result was proved, not what it claims, so it adds nothing. I count this as a match.
- **Result is the hypothesis restated.** Result implies Hypothesis at once: γ+1 < ω₁, so ℵ_{γ+1} < ℵ_{ω₁}. Hypothesis implies Result by one ZFC step. König gives cf(2^ℵ_ω) > ℵ_ω, which rules out every countable limit index, since those all have cofinality ω. So under ZFC the two statements are equivalent. The only "wild" part of Result, that the index is countable, is the hypothesis copied word for word. The successor/regular part already holds in ZFC without the hypothesis. A strong limit ℵ_ω gives 2^ℵ_ω = max pcf{ℵ_n}. A max pcf is always regular, and it is < ℵ_{ω₄}, and every regular cardinal in that range is a successor. The write-up itself admits that Shelah's bound plus König already gives the successor part. Under the rubric (restatement, or hypothesis used only trivially), this is NO.
- **Novelty.** The facts are standard: 2^ℵ_ω = max pcf{ℵ_n} when ℵ_ω is a strong limit; this value is regular; König gives cf(2^κ) > κ; and Shelah's < ℵ_{ω₄} bound. Whether ℵ_ω can be a strong limit with 2^ℵ_ω ≥ ℵ_{ω₁} is listed as open. Repackaging that open bound with König gives nothing new.
- **Search:** "aleph_omega strong limit 2^aleph_omega regular cardinal max pcf successor cardinal Shelah aleph_omega_4". Sources:
  - [Jech, ω₄ exposition](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
  - [Jech–Shelah, Possible pcf algebras](https://arxiv.org/pdf/math/9412208)
  - [Shelah, arXiv math/9201251](https://arxiv.org/pdf/math/9201251)
  - [Weak diamond and pcf theory](https://arxiv.org/pdf/2405.03142)
  - [On a Conjecture of Tarski](https://ar5iv.arxiv.org/html/math/9201247)
  - [Wikipedia, Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
- **Verdict:** not worth keeping.
