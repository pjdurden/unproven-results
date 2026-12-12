# A Lee-Wick partner has residue exactly -1, sits at M + iΓ/2, and the extra residues of each species sum to -1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [072-a-lee-wick-partner-has-residue-exactly-1-sits-at-m-i-2-and-t-try1.lean](072-a-lee-wick-partner-has-residue-exactly-1-sits-at-m-i-2-and-t-try1.lean)

## Result
Take any world that satisfies the Lee-Wick hypothesis. Then for every species i:

1. **Spectral sum rule.** The residues of all extra poles add up to exactly -1. Equivalently, the light pole's residue plus all extra residues gives 1 + Σ r_q = 0. Since the partner already accounts for -1, the residues of all other extra poles must sum to zero.
2. **The partner is fixed.** Some extra pole q has:
   - residue exactly -1. The hypothesis only says the norm is negative; here its size is forced to be the light pole's residue with the sign flipped.
   - mass larger than the light mass;
   - width Γ > 0;
   - position exactly M + iΓ/2, the mirror image of an ordinary resonance at M - iΓ/2.

## How it follows from the hypothesis
1. `lim_one`: for any constants a and c, p · a/(p + c) tends to a as p → ∞. The proof writes the expression as a - a·c/(p + c), which holds once p > -c, and uses that p + c → ∞.
2. `lim_pair`: from step 1, p² · D_pair(p²) tends to 1 + r_q.
3. `lim_list`, by induction on the list of poles: p² · Σ_q r_q/(p² + M_q²) tends to Σ_q r_q. With step 1, `lim_prop` gives that p² · D(p²) tends to 1 + Σ_q r_q.
4. `main`: the hypothesis supplies a partner q with `PairUVFinite`. A limit is unique (`tendsto_nhds_unique`), so 1 + r_q = 0 and r_q = -1.
5. The hypothesis also gives `UVFinite` for the full propagator. Uniqueness of the limit in step 3 then gives 1 + Σ r = 0.
6. The acausality clause gives Im pos > 0. So the modelling assumption |Im pos| = Γ/2 becomes Im pos = +Γ/2. Together with Re pos = M, this gives pos = M + iΓ/2.

## Why the hypothesis is needed
In the ordinary world with no partner pole (`plainWorld`), the sum of extra residues is the empty sum, 0, not -1, so Result fails. The sum rule comes only from the finiteness clauses: each pole contributes its residue to the large-p² limit of p² · D, and asking for that limit to be zero forces the cancellation. The upper-half-plane condition is what picks +iΓ/2 rather than -iΓ/2. The modelling assumptions alone leave that side open.

```lean
/-- Total residue carried by the extra poles of species `i`. -/
def residueSum (w : World) (i : Fin w.n) : ℝ :=
  ((w.extraPoles i).map Pole.residue).sum

def Result (w : World) : Prop :=
  ∀ i : Fin w.n, residueSum w i = -1 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ w.lightMass i < q.mass ∧
      q.pos = (⟨q.mass, q.width / 2⟩ : ℂ) ∧ 0 < q.width
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text claims the same four things Result does, and nothing more: the extra residues sum to −1; some extra pole q has residue −1; that pole has mass above the light mass and width Γ > 0; and it sits at M + iΓ/2. The line "1 + Σr = 0, so the other extra poles sum to 0" is just a rewording of the sum rule, not an extra claim.
- **FROM_WILD.**
  - **Residue −1.** The hypothesis includes `PairUVFinite`: p²·(1/(p²+m²) + r/(p²+M²)) → 0. That limit is 1 + r, so r = −1 is just the hypothesis restated through a one-line limit. The hypothesis effectively defines the partner as the pole that cancels the light pole exactly.
  - **Sum rule Σr = −1.** This is the same elementary large-p² limit applied to `UVFinite`, so it is ordinary arithmetic on partial fractions. It is the standard Pauli–Villars-type condition that the residues sum to zero once you include the light pole.
  - **Position M + iΓ/2.** This comes only from `0 < pos.im` together with the modelling axioms `|pos.im| = Γ/2` and `pos.re = M`, which just resolves the absolute value.
  - **Mass ordering and Γ > 0.** These are copied straight from the hypothesis.
  - **Unused parts.** The `PoleAt` clause (that the propagator really is singular there, i.e. genuine acausality) is never used. The acausality condition only picks the sign of Im. Nothing in Result depends on effects coming before causes or on any non-trivial physics. The proof just unpacks the hypothesis's own conjuncts.
- **NOVELTY.**
  - Grinstein–O'Connell–Wise (arXiv:0704.1845) already writes the propagator in the form 1/p² − 1/(p²+M²). In the Lee-Wick literature the residue −1 partner is treated as a physical Pauli–Villars regulator. Its complex-conjugate pole pair at M ± iΓ/2 is textbook Lee–Wick (Lee–Wick 1969/70; Anselmi, "Fakeons and Lee-Wick models"; Anselmi–Piva, "A new formulation of Lee-Wick quantum field theory").
  - Search: "Lee-Wick propagator partner residue -1 pole complex conjugate M + i Gamma/2 Pauli-Villars sum rule". It returned the standard Lee-Wick and complex-ghost literature, including pair sum rules of the form Z + Z* = 1 + C. That search did not turn up an explicit Pauli–Villars citation; that link comes from GOW and the standard literature, not from this search.
- **Verdict:** Not worth keeping. Result is a restatement of the hypothesis plus one elementary limit, and the content is already well known.

Sources:
- [Grinstein, O'Connell, Wise 2007, arXiv:0704.1845](https://arxiv.org/abs/0704.1845)
- [Fakeons and Lee-Wick Models](https://arxiv.org/pdf/1801.00915)
- [A new formulation of Lee-Wick quantum field theory](https://arxiv.org/pdf/1703.04584)
- [Asymptotic Quantum Dynamics of Ghost Fields](https://arxiv.org/pdf/2605.29047)
- [Complex poles and spectral function of Yang-Mills theory](https://arxiv.org/pdf/1812.03116)
- [Superrenormalizable quantum gravity with complex ghosts](https://arxiv.org/pdf/1512.07600)
- [Donoghue–Menezes (par.nsf.gov)](https://par.nsf.gov/servlets/purl/10098230)
