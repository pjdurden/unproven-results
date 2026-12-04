# Every charged quark and lepton contains a constituent with at most half its charge (measured along its own charge)

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [069-every-charged-quark-and-lepton-contains-a-constituent-with-a-try3.lean](069-every-charged-quark-and-lepton-contains-a-constituent-with-a-try3.lean)

## Result

Take any quark or lepton f with electric charge Q (2/3, -1/3, -1 or 0).

1. **A "soft" constituent.** f contains a constituent of charge q with q·Q ≤ Q²/2. For a charged fermion this means q/Q ≤ 1/2. So the constituent's charge is opposite in sign to Q, or zero, or at most half of Q in the same direction. Three examples:
   - the electron must contain a constituent with charge ≥ -1/2;
   - the up quark must contain one with charge ≤ 1/3;
   - the down quark must contain one with charge ≥ -1/6.
2. **A same-sign constituent.** If Q ≠ 0, f also contains a constituent whose charge has the same sign as Q.

So no charged quark or lepton is made only of copies of its own charge, or of anything larger. Its charge always has to be shared out, either as fractions or with partial cancellation. In the Standard Model picture this fails: the electron's only constituent is itself, with charge -1.

## How it follows from the hypothesis

1. Compositeness (the first part of `Hypothesis`) gives n = |content f| ≥ 2.
2. Charge adds over constituents: Σ q_b = Q. Multiply by Q to get Σ q_b·Q = Q² (`sum_map_mul`, `charge_add`).
3. Suppose every constituent had q_b·Q > Q²/2. Pick one constituent, split it off, and bound the rest from below (`card_mul_le_sum`). That gives a strict bound (`card_mul_lt_sum`): Σ q_b·Q > n·Q²/2.
4. Since n ≥ 2 and Q² ≥ 0, n·Q²/2 ≥ Q². Together with step 3 this gives Q² > Q², a contradiction. So some constituent has q_b·Q ≤ Q²/2.
5. For the second part, suppose Q ≠ 0 and every constituent had q_b·Q ≤ 0. Then Σ q_b·Q ≤ 0 (`sum_nonpos'`). But Σ q_b·Q = Q² > 0, a contradiction.

## Why the hypothesis is needed

Step 4 is the only place where n ≥ 2 is used, and it is essential. When n = 1, the single constituent has q = Q, and q·Q = Q² > Q²/2 whenever Q ≠ 0.

- **`elementaryWorld`:** the up quark is its own single basic field, with charge 2/3. Then q·Q = 4/9 > 2/9, so the result fails.
- **Fewer basic species does not help:** any world with fewer than 12 basic species where some charged fermion is a single basic field fails in the same way. The result depends on compositeness, not on counting species.

```lean
/-- Every quark and lepton `f` (charge `Q`) contains a constituent of charge `q` with
`q * Q ≤ Q^2 / 2` (at most half its charge along its own charge direction), and if `Q ≠ 0`
also a constituent whose charge has the same sign as `Q`. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion,
    (∃ b ∈ w.content f, w.basicCharge b * smCharge f.2 ≤ smCharge f.2 ^ 2 / 2) ∧
    (smCharge f.2 ≠ 0 → ∃ b ∈ w.content f, 0 < w.basicCharge b * smCharge f.2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The detailed English (items 1 and 2) states exactly the two conjuncts of `Result`, with the "q·Q ≤ Q²/2" direction made clear. The worked examples are correct (e⁻: q ≥ −1/2; u: q ≤ 1/3; d: q ≥ −1/6). There are two small problems. The one-line headline ("at most half its charge") leaves out the same-sign conjunct. Read without its parenthetical, it would suggest |q| ≤ |Q|/2, which is false and is not what `Result` says. The prose "its charge always has to be shared out" is commentary rather than a formal claim. The text attached to the Result is therefore acceptable, though the headline overstates it if read alone.
- **From the wild part: no.**
  - **Conjunct 1** is the averaging (pigeonhole) principle: if n ≥ 2 real numbers sum to S, at least one is ≤ S/2. Apply it to the numbers q_b·Q, which sum to Q². The only thing the hypothesis contributes is the bare inequality card ≥ 2. The physics of compositeness (binding, compositeness scale, generations as excitations, `radius`, `mass`) plays no part. The second half of the hypothesis (fewer basic species than fermions) is never used, as the write-up itself admits. This is instantiated, decorative use: in effect "a sum of at least two terms has a term at most half the total."
  - **Conjunct 2** does not depend on the hypothesis at all. If Σq_b = Q ≠ 0, some q_b has the same sign as Q. That follows from `charge_add` alone and holds for n = 1 too: in `elementaryWorld` the single constituent has the same sign trivially. So half of `Result` comes straight from the modelling assumptions.
  - **Physically**, "some constituent carries at most half the charge" is just what a bound state of ≥ 2 additive charges means. It is not a prediction that could be tested against preon phenomenology, such as contact-interaction limits above about 7 TeV. Every concrete preon model (rishons, Pati–Salam preons, Harari–Shupe) satisfies it by construction.
- **Novelty.** I ran one search: "preon composite fermion constituent charge at most half fermion charge bound state theorem". No paper states this bound as a theorem. That is because it is elementary arithmetic, not because it is new. The closest hits:
  - Weinberg–Witten-type no-go theorems for composites: https://arxiv.org/pdf/hep-ph/9905357
  - Model-specific preon charge-sum rules: https://arxiv.org/pdf/0909.3646 and https://arxiv.org/pdf/1305.6772
  - Fractional quasiparticle charge in the FQH composite-fermion literature: https://pdf.arxiv.org/pdf/cond-mat/0412333
  - Other results: https://arxiv.org/pdf/hep-th/9610190, https://arxiv.org/pdf/hep-ph/0103317, https://arxiv.org/pdf/1009.2781, https://arxiv.org/pdf/1805.03013, https://www.Wikipedia.org/wiki/Fermi_sea
- **Verdict: do not keep.** The Result is a correctly stated but trivial averaging consequence of "at least two additive parts." The non-trivial content of the preon hypothesis is not used.
