# Local deterministic hidden variables put a lower bound on how strongly settings shift the hidden-variable distribution

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [002-local-deterministic-hidden-variables-put-a-lower-bound-on-ho-try2.lean](002-local-deterministic-hidden-variables-put-a-lower-bound-on-ho-try2.lean)

## Result

Take any world in which the superdeterminism hypothesis holds, any Bell test in it, and any CHSH quadruple of settings `(i, i', j, j')`. Use `(i', j')` as the reference pair. Then there is a measurable set `S` of hidden-variable values and a setting pair `(k, l)` such that

  |CHSH(i,i',j,j')| − 2 ≤ 6 · | P(λ ∈ S | k, l) − P(λ ∈ S | i', j') |.

In words, however far the observed CHSH value goes above 2, changing the settings must move the hidden-variable distribution by at least a sixth of that excess. In the test that the hypothesis says violates CHSH, the right-hand side is strictly positive. The model in the frozen file has CHSH = 2.8. There, some hidden-variable event must change its probability by at least 2/15 when the settings change. So the result gives a minimum size for measurement dependence, not only the fact that it exists.

## How it follows from the hypothesis

1. `LocalDeterministic` gives, almost surely, `A = F(a, λ)` and `B = G(b, λ)` with `F` and `G` measurable. For each setting pair, let `E(k,l) = {r | F(k,r) = G(l,r)}`. This set is measurable (`Emeas`).
2. The formula `corr(k,l) = 2·P(A = B | k,l) − 1` holds with no hidden-variable assumption. The proof splits the setting event into four outcome cells that are pairwise disjoint and measurable (`corr_formula`).
3. Under local determinism, the event `{A = B, a = k, b = l}` equals `{λ ∈ E(k,l), a = k, b = l}` almost everywhere (`QL`). So `corr(k,l) = 2·P(λ ∈ E(k,l) | k,l) − 1`.
4. Bool logic (`bool3`, `bool4`) gives two inclusions: E(i,j) ∩ E(i,j') ∩ E(i',j) ⊆ E(i',j'), and E(i',j') ⊆ E(i,j) ∪ E(i,j') ∪ E(i',j).
5. Condition all four sets on the reference pair `(i', j')` and call their probabilities ρ₁, ρ₂, ρ₃, ρ₄. Inclusion–exclusion and subadditivity (`bellSets`) give 0 ≤ ρ₁ + ρ₂ + ρ₃ − ρ₄ ≤ 2. This is the CHSH inequality for a single distribution of λ that does not depend on the settings.
6. The actual CHSH value is 2(c₁ + c₂ + c₃ − ρ₄) − 2, where each cₖ is the probability of the same set given its own setting pair. Hence |CHSH| ≤ 2 + 2Σ|cₖ − ρₖ|. So at least one of the three gaps |cₖ − ρₖ| is at least (|CHSH| − 2)/6 (`chshAlg`). That set and its setting pair are the required `S` and `(k, l)` (`chshBound`, `main`).

## Why the hypothesis is needed

Take the frozen world `mkWorld (fun _ => 0)`. Its settings, outcomes and quantum statistics are the same as in the satisfying model, so CHSH = 2.8. The difference is that the hidden variable is constant. Every conditional probability `P(λ ∈ S | k,l)` then equals `P(0 ∈ S)`. The right-hand side is therefore 0 while the left-hand side is positive, and `Result` fails. In that world the outcomes are not local deterministic functions of `(setting, λ)`. The local hidden-variable part of the hypothesis is what ties the observed violation to a measurable shift in the distribution of λ.

```lean
open MeasureTheory

/-- CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Probability that the hidden variable lies in `S`, given the setting pair `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- In every Bell test, the excess of any CHSH combination over 2 is at most six times the
shift that some change of settings produces in the probability of some hidden-variable event. -/
def Result (w : World) : Prop :=
  ∀ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB),
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condLam (w.test e) S k l - condLam (w.test e) S i' j'|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches `Result`. Since 6·0.8/6 = 0.8 → (2.8 − 2)/6 = 2/15, the 2/15 figure is correct. The counterexample world `mkWorld (fun _ => 0)` does make `Result` fail: λ is constant, so the right-hand side is 0 while CHSH is 2.8. The positivity remark for the violating test follows directly. I don't see any overclaim.
- **The wild part isn't what proves it.** The proof sketch uses only `LocalDeterministic`, meaning A = F(a,λ) and B = G(b,λ). That is the ordinary assumption behind Bell's theorem. It does not use:
  - `¬SettingIndependent`, which is the actual superdeterministic claim;
  - `FixedByInitialData`;
  - `QuantumStatistics`;
  - `BellViolation`.

  So the result holds for any local deterministic hidden-variable model, superdeterministic or not. It is the standard CHSH argument with measurement independence relaxed: the CHSH inequality for one λ-distribution, plus a total-variation correction for each setting pair. Whenever |CHSH| ≤ 2 the bound holds trivially. The "why the hypothesis is needed" example only removes local determinism, so it says nothing about the superdeterminism premise. The hypothesis is used in a decorative way.
- **Novelty.** This is Hall's relaxed Bell–CHSH bound for deterministic models, CHSH ≤ 2 + 3M, where M is the L1 distance between the λ-distributions for different setting pairs (Hall, PRL 105, 250404 (2010), arXiv:1007.5518). Taking a supremum over S, 6·max_S |ΔP(S)| = 6·TV = 3·L1 = 3M, so the result is Hall's bound measured against one reference setting pair. Hall also showed that bound is tight. Friedman, Guth, Hall, Kaiser and Gallicchio (arXiv:1809.01307) give refined versions with per-observer parameters. The 2/15 for this model is a special case of the same bound.
- **Verdict:** not worth keeping. It is a known bound, and it rests on local determinism rather than on superdeterminism.

Search: "Hall measurement dependence CHSH bound deterministic models 2+3M".

Sources:
- [Hall 2010, Local deterministic model of singlet state correlations based on relaxing measurement independence (arXiv:1007.5518)](https://www.arxiv.org/abs/1007.5518)
- [Friedman, Guth, Hall, Kaiser, Gallicchio, relaxed Bell inequalities with measurement dependence (arXiv:1809.01307)](https://arxiv.org/pdf/1809.01307)
- [Recent preprint restating Hall's relaxed CHSH bound 2+3M (arXiv:2608.18886)](https://arxiv.org/pdf/2608.18886)
- [Hall-type bounds for GHZ–Mermin (arXiv:2608.00124)](https://arxiv.org/pdf/2608.00124)
