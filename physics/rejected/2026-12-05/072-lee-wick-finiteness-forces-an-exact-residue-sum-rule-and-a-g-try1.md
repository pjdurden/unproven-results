# Lee–Wick finiteness forces an exact residue sum rule and a ghost with residue exactly −1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [072-lee-wick-finiteness-forces-an-exact-residue-sum-rule-and-a-g-try1.lean](072-lee-wick-finiteness-forces-an-exact-residue-sum-rule-and-a-g-try1.lean)

## Result
In any world where the hypothesis holds, every species i satisfies two things.

1. **Residue sum rule.** The light pole's residue plus the residues of all extra poles adds up to exactly zero: 1 + Σ_q r_q = 0.
2. **Exact ghost.** Among the extra poles there is a heavier partner, lying in the upper half energy plane (the acausal one), whose residue is exactly −1. Its negative norm cancels the light state's norm exactly.

Together these imply that the residues of all the other extra poles of that species must sum to zero. The hypothesis itself only says "some negative residue" and "the propagator decays faster than 1/p²". Neither of these is a numerical statement.

## How it follows from the hypothesis
1. `lim_frac`: for any real a and c, p · c/(p+a) → c as p → ∞. Once p > −a, the expression equals c − c·a/(p+a), and the second term goes to 0.
2. `lim_list`: by induction on the list of extra poles, p · Σ_q r_q/(p+M_q²) → Σ_q r_q. Each term is handled by step 1, and the limits add.
3. `pair_rule`: if p·(1/(p+m²) + r/(p+M²)) → 0, then by steps 1 and 2 the same function also tends to 1 + r. Limits in ℝ are unique, so 1 + r = 0.
4. From the hypothesis, pick the partner q. The pair condition (PairUVFinite) and step 3 give q.residue = −1. The hypothesis also says q is heavier than the light pole and that 0 < Im q.pos.
5. UV finiteness of the full propagator says p·D(p) → 0. Steps 1 and 2 say p·D(p) → 1 + Σ r_q. By uniqueness of limits, 1 + Σ r_q = 0.

## Why the hypothesis is needed
In `plainWorld`, an ordinary species with no partner, the total residue is 1, not 0. So the result fails there. The sum rule and the exact −1 ghost come only from the Lee–Wick requirement that the partner alone, and the full propagator, cancel the light pole's 1/p² tail.

```lean
/-- Total residue of species `i`: the light pole's `+1` plus all extra residues. -/
def totalResidue (w : World) (i : Fin w.n) : ℝ :=
  1 + ((w.extraPoles i).map Pole.residue).sum

/-- Residue sum rule, plus an acausal heavy ghost of residue exactly `-1`. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, totalResidue w i = 0 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ w.lightMass i < q.mass ∧ 0 < q.pos.im
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes the Result correctly. The Result says the total residue is 0 for each species, and that there is an extra pole with residue exactly −1 that is heavier than the light pole and sits in the upper half-plane (Im pos > 0). The claim that "the other residues sum to zero" follows directly from those two parts, so it is not an overclaim. The title "Lee–Wick finiteness forces…" is accurate in a narrow sense: the finiteness conditions are the only parts of the hypothesis that do any work.
- **FROM_WILD.** This part is fatal. The two numerical conclusions are elementary asymptotics of the definitions, not consequences of the physics. If D(p²) = Σ rₖ/(p² + Mₖ²), then p²·D tends to Σ rₖ. So the condition p²·D → 0 is the same statement as Σ rₖ = 0. Hence:
  - The pair version, `PairUVFinite`, unpacks to 1 + r_q = 0, which gives r_q = −1.
  - The full version, `UVFinite`, unpacks to 1 + Σ r = 0, which is the sum rule.

  The remaining parts, "heavier than the light pole" and Im pos > 0, are copied straight from the hypothesis. The wild content (acausality, `PoleAt` in the upper half-plane, a negative-norm partner) is never used: `PoleAt` and `0 < width` play no role. The Result is a restatement of the modelling definition of "UV finite" plus a projection of conjuncts. The `plainWorld` contrast does not change this: it only shows that the hypothesis is not vacuous, not that the result depends on its wild part. Calling −1 a "derived numerical statement" is misleading, because `PairUVFinite` encodes it by definition.
- **NOVELTY.** This is textbook material. The Pauli–Villars regulator conditions Σ cᵢ = 0 (and Σ cᵢMᵢ² = 0 for faster falloff) are exactly this sum rule. The Lee–Wick propagator 1/(p²−m²) − 1/(p²−M²), with a ghost of residue −1 and 1/p⁴ falloff, is standard and appears in Grinstein–O'Connell–Wise (arXiv:0704.1845) and in later work. My search did not return a page that states the residue sum rule in exactly these words, but the propagator-difference form, the negative-residue heavy pole and the 1/p⁴ falloff all appear in the sources below.
- **Verdict:** Do not keep. It is a tautology of the definitions wrapped in Lee–Wick language.

Sources:
- [Ghost Problems from Pauli-Villars to Fourth-Order Quantum Gravity (arXiv:2004.00376)](https://arxiv.org/pdf/2004.00376)
- [Unitarity of loop diagrams for the ghost-like 1/(k²−M₁²)−1/(k²−M₂²) propagator (arXiv:1801.03220)](https://arxiv.org/pdf/1801.03220)
- [Perturbative unitarity of Lee-Wick quantum field theory (arXiv:1703.05563)](https://arxiv.org/pdf/1703.05563)
- [Massive poles in Lee-Wick quantum field theory (arXiv:1812.03603)](https://arxiv.org/pdf/1812.03603)
- [Lee-Wick phenomenology thesis (arXiv:1210.8061)](https://arxiv.org/pdf/1210.8061)
- [Lee-Wick pseudo-electrodynamics (arXiv:2411.00314)](https://arxiv.org/pdf/2411.00314)
