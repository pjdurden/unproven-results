# Lee–Wick sum rule: each species' residues sum to zero, and its acausal partner has residue exactly −1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [072-lee-wick-sum-rule-each-species-residues-sum-to-zero-and-its-try1.lean](072-lee-wick-sum-rule-each-species-residues-sum-to-zero-and-its-try1.lean)

## Result
Take any world that satisfies the Lee–Wick hypothesis. Then for every species i:

1. **Sum rule.** Add the residues of every pole in the species' propagator: the light pole's `+1` and the residues of all extra poles. The total is exactly zero. This is a superconvergence sum rule, meaning the norms of all the species' states cancel.
2. **The partner is fixed exactly.** There is an extra pole whose residue is exactly `−1`. Its mass is above the light mass and its width is positive. Its position satisfies `Im E = +width/2`, so it sits at exactly `M + iΓ/2`, in the upper half-plane.

As a result, any extra poles beyond the partner must have residues that add to zero. Every additional wrong-sign state needs positive-norm states that cancel it exactly.

## How it follows from the hypothesis
1. `term_tend`: for any `r` and any `c ≥ 0`, `p·r/(p+c) → r` as `p → ∞`. Rewrite the term as `r − rc/(p+c)`; the second part tends to 0.
2. `list_tend`: by induction on any list of poles, `p · Σ_q r_q/(p+M_q²) → Σ_q r_q`.
3. `full_tend`: applying steps 1 and 2 to the light pole and the list gives `p · D_i(p) → 1 + Σ_q r_q`.
4. `pair_tend`: `p · D_pair(p) → 1 + r_partner`.
5. The hypothesis gives `UVFinite`, so the same function also tends to 0. Limits are unique, so `1 + Σ r_q = 0`. This is the sum rule.
6. The hypothesis gives `PairUVFinite`. Uniqueness of limits gives `1 + r_partner = 0`, so `r_partner = −1`.
7. The world axiom gives `|Im pos| = width/2`, and the hypothesis gives `Im pos > 0`. So the absolute value can be dropped, and `Im pos = width/2` exactly.

## Why the hypothesis is needed
Take the ordinary world with no extra poles. Its total residue is `1 + 0 = 1 ≠ 0`, so the sum rule fails, and there is no partner. Without the Lee–Wick cancellation, the world keeps an unbalanced `+1` norm. The exact value `−1` and the zero total both come from the UV-finiteness part of the wild claim. The upper half-plane position comes from its acausality part.

```lean
/-- Total spectral residue of species `i`: the light pole's `+1` plus all extra residues. -/
def totalResidue (w : World) (i : Fin w.n) : ℝ :=
  1 + ((w.extraPoles i).map Pole.residue).sum

def Result (w : World) : Prop :=
  ∀ i : Fin w.n, totalResidue w i = 0 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ w.lightMass i < q.mass ∧
      q.pos.im = q.width / 2 ∧ 0 < q.width
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: don't keep it.** The result restates hypothesis clauses that were defined to give it. It is not a consequence of the wild physics.

**Match.** Each part of the English corresponds to a part of `Result`: total residue 0, a partner with residue −1, mass above the light mass, positive width, and `Im pos = width/2`. Three small overreaches:
- "Sits at exactly M + iΓ/2" also uses `Re pos = mass`. That comes from the `World` axiom `pole_re`, not from `Result`. It holds in every `World`, so it is harmless.
- "Extra poles beyond the partner must sum to zero" is a one-line corollary of `Result`.
- "Norms of all states cancel" is commentary, not a theorem.

None of these adds real content, so MATCH is YES, but they are worth noting.

**Why FROM_WILD is NO:**
- **Sum rule.** Every propagator in this model is a finite sum of terms 1/(p²+m²). For such a sum, p²·D(p²) → 1 + Σ r_q is elementary. So `UVFinite` (defined as p²·D → 0) is *equivalent* to `totalResidue = 0`. The hypothesis was written as the conclusion in another form.
- **Partner residue.** In the same way, `PairUVFinite` is equivalent to `1 + r_partner = 0`, so the residue is exactly −1.
- **Position.** `Im pos = width/2` only drops an absolute value: `|Im pos| = width/2` from the `World` axiom plus `0 < Im pos` from the hypothesis.
- **The acausal part is barely used.** It enters only through that sign condition. `PoleAt`, which is the "effects before causes" content, plays no part in the proof. Neither do the conditions `lightMass < mass` and `0 < width`; they are copied straight from the hypothesis.
- **What's left is arithmetic.** Once the hypothesis is unfolded, the result is just limit-uniqueness on a finite partial-fraction sum. The real Lee–Wick claims (that negative-norm states don't break unitarity, that the hierarchy problem is solved, that the acausality is only microscopic) are never touched.

**Novelty.** This is the standard Pauli–Villars / Lee–Wick condition:
- Regulator coefficients must satisfy Σ cᵢ = 0 (with Σ cᵢmᵢ² = 0 at the next order) for p^{-4} UV falloff.
- The Lee–Wick propagator 1/p² − 1/(p²−M²) has partner residue −1 by construction (Grinstein–O'Connell–Wise 2007; the Lee–Wick SM review).
- arXiv:2104.11195 states the higher-order partial-fraction sum rule Σ dₖmₖ² = 0 explicitly.

My one search didn't return a page that states the plain "sum of residues = 0" in those words. The rule is textbook Pauli–Villars, not something new here.

Searches: one query, "Lee-Wick propagator partner residue -1 sum of residues zero Pauli-Villars superconvergence".

Sources:
- [arXiv:0704.1845 – Grinstein, O'Connell, Wise](https://arxiv.org/abs/0704.1845)
- [The Lee Wick Standard Model (arXiv:0908.3872)](https://arxiv.org/pdf/0908.3872)
- [Asymptotic nonlocality (arXiv:2104.11195)](https://arxiv.org/pdf/2104.11195)
- [arXiv:1812.03603 (Donoghue–Menezes, pole structure)](https://arxiv.org/abs/1812.03603v2)
- [Superrenormalizable quantum gravity with complex ghosts (arXiv:1512.07600)](https://arxiv.org/pdf/1512.07600)
