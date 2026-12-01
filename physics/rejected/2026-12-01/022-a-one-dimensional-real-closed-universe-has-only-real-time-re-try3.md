# A one-dimensional real closed universe has only real, time-reversal-symmetric amplitudes

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [022-a-one-dimensional-real-closed-universe-has-only-real-time-re-try3.lean](022-a-one-dimensional-real-closed-universe-has-only-real-time-re-try3.lean)

## Result

Take any two closed-universe preparations a and b. Their nonperturbative overlap is symmetric under swapping the two, ⟨a|b⟩ = ⟨b|a⟩. It is also a real number whose square equals the product of the two norms, ⟨a|b⟩·⟨a|b⟩ = ⟨a|a⟩⟨b|b⟩.

In physical terms, the gravitational path integral cannot tell which preparation came first: preparing a and projecting onto b gives the same amplitude as the reverse order. Complex phases, which ordinary quantum mechanics needs for interference and time-reversal-odd effects, are absent from every closed-universe overlap.

The input that carries the argument is the "real" clause (iii), combined with the positivity of the path-integral inner product. The complex-dimension clause (ii) is not used. A low real rank is a constraint only on Re G. Positivity is what pushes that constraint onto Im G, and it does so through a Cauchy–Schwarz squeeze.

## How it follows from the hypothesis

1. **Hermiticity** (`herm_entry`). The 2×2 Gram matrix of the pair (a, b) is positive semidefinite, so it is Hermitian. This gives G(b,a) = conj G(a,b), and G(a,a) and G(b,b) are real.
2. **Cauchy–Schwarz from positivity** (`det_nonneg_entry`). A PSD matrix has determinant ≥ 0. So G(a,a)G(b,b) − G(a,b)G(b,a) ≥ 0. Taking the real part and using step 1: Re G(a,a)·Re G(b,b) ≥ (Re G(a,b))² + (Im G(a,b))².
3. **Real rank ≤ 1 forces the real determinant to vanish** (`re_det_zero`). If the real 2×2 matrix Re G on (a, b) had nonzero determinant, it would be invertible and so have rank 2. Clause (iii) rules that out. So Re G(a,a)·Re G(b,b) = Re G(a,b)·Re G(b,a) = (Re G(a,b))².
4. **The squeeze.** Steps 2 and 3 together give (Im G(a,b))² ≤ 0, so Im G(a,b) = 0.
5. **Conclusion.** With Im G(a,b) = 0, step 1 gives G(b,a) = G(a,b). Step 3, now an identity between real numbers, gives G(a,b)² = G(a,a)G(b,b).

## Why the hypothesis is needed

Take the world where state 0 is |1⟩ and every other state is i|1⟩ (the `phaseVec` world). It is a legitimate path-integral world: the inner product is positive semidefinite, it has complex dimension one, and it has a nonzero norm. But G(0,1) = −i and G(1,0) = i, so the overlap is not symmetric and not real. Positivity together with clause (ii) alone does not give the result. The realness of the one-dimensional space is what removes the phase.

```lean
/-- Every nonperturbative closed-universe overlap is symmetric under exchanging the two
  preparations (time-reversal symmetric, hence real), and its square equals the
  product of the two norms. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a ∧ w.G a b * w.G a b = w.G a a * w.G b b
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean `Result` only says G(a,b) = G(b,a) and G(a,b)² = G(a,a)G(b,b). The English claims more than that.
  - It says the overlap "is also a real number" and that complex phases are "absent from every closed-universe overlap". That follows only after adding the modelling assumption `G_psd` (Hermiticity), so it isn't part of `Result`.
  - It reads the bra–ket swap ⟨a|b⟩ = ⟨b|a⟩ as time-reversal symmetry ("the path integral cannot tell which preparation came first"). That's wrong. Swapping the bra and ket is complex conjugation of the overlap. Time reversal is an antiunitary operator acting on the states, and nothing in the model represents it.
  - The claim that QM "needs" complex phases for interference is also unrelated to what was proved.
- **FROM_WILD fails.** Clause (iii) says the real Gram matrix Re G has rank ≤ 1 for every finite family. `Result` just restates that for a pair of states: the vanishing 2×2 minor is G(a,b)² = G(a,a)G(b,b). The only extra work is a Cauchy–Schwarz step, using the PSD modelling assumption, to remove Im G. That is undergraduate linear algebra: if a PSD Hermitian form has a realification of rank ≤ 1, it is a real rank-1 form. So the result is a special case of the hypothesis's own "real" clause plus the modelling axioms. It adds nothing physical, and it says nothing about the actual wild content (that wormholes collapse the space to one dimension).
- **NOVELTY: KNOWN.** In HUZ, realness is part of the proposal from the start. The fundamental space is a real one-dimensional space, with an orthogonal rather than unitary encoding map, motivated by CRT being a gauge symmetry. Real, symmetric overlaps of rank 1 are therefore stated, or immediate, in the source. Akers et al. discuss the same structure.
- Search: one query, "Harlow Usatyuk Zhao closed universe one-dimensional real Hilbert space inner product real".
- Sources:
  - [arXiv 2501.02359](https://arxiv.org/abs/2501.02359)
  - [HTML v2](https://arxiv.org/html/2501.02359v2)
  - [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
  - [Akers et al. 2503.09681](https://pdf.arxiv.org/pdf/2503.09681)
- Verdict: not worth keeping.
