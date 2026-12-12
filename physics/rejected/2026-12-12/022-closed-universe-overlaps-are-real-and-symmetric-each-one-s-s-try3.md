# Closed-universe overlaps are real and symmetric, each one's square is the product of the two norms, and a real-weighted superposition can cancel any nonnull pair

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [022-closed-universe-overlaps-are-real-and-symmetric-each-one-s-s-try3.lean](022-closed-universe-overlaps-are-real-and-symmetric-each-one-s-s-try3.lean)

## Result
Take any two closed-universe preparations a and b. In any world that satisfies the hypothesis, the nonperturbative overlaps obey three things:

1. **Symmetry (no time-reversal-odd interference).** The overlap is the same in both directions: G(a,b) = G(b,a). So the overlap is real, and complex conjugation (antiunitary time reversal acting on amplitudes) cannot tell a pair of preparations from its reverse.
2. **Squared overlap equals the product of norms.** G(a,b)² = G(a,a)·G(b,b). This is the square of the overlap itself, not its modulus squared. Every overlap is therefore exactly ±√(G(a,a)G(b,b)): any two nonnull preparations are either perfectly in phase or perfectly out of phase.
3. **Real-weight cancellation.** If b has nonzero norm, there is a real number t such that the superposition |a⟩ + t|b⟩ is a null state: G(a,a) + t(G(a,b)+G(b,a)) + t²G(b,b) = 0. So two Euclidean preparations with real relative weight can always be tuned to interfere to nothing.

## How it follows from the hypothesis
1. `rank_le_one_det`: a 2×2 matrix of rank ≤ 1 has determinant 0. If the determinant were nonzero, the matrix would be invertible and have rank 2.
2. `gram_det_C`: apply step 1 to the complex Gram matrix of the pair (a,b), using clause (ii). This gives G(a,a)G(b,b) = G(a,b)G(b,a).
3. `gram_det_R`: apply step 1 to the real Gram matrix, using clause (iii), the "real" part of the claim. This gives Re G(a,a)·Re G(b,b) = Re G(a,b)·Re G(b,a).
4. `herm`, `diag_im`: the positive semidefinite Gram matrix is Hermitian. So conj G(b,a) = G(a,b), and the norms G(a,a) and G(b,b) are real.
5. `key`: take the real part of step 2 and compare it with step 3. The result is (Im G(a,b))² = 0. So G(a,b) is real, G(b,a) = G(a,b), and step 2 becomes G(a,b)² = G(a,a)G(b,b).
6. `cancel` and `main`: since G(a,b) and G(b,b) are real, t = −Re G(a,b)/Re G(b,b) is a real number whose complex cast equals −G(a,b)/G(b,b). A field identity, using G(a,b)² = G(a,a)G(b,b), then makes the quadratic norm vanish.

## Why the hypothesis is needed
The "real" clause (iii) is what does the work. Clause (ii) and positivity alone are not enough. In the `phaseVec` world the nonperturbative Hilbert space is complex one-dimensional, but two preparations differ by the phase i. Their overlaps are G(0,1) = −i and G(1,0) = i, so the symmetry fails. In the same world G(0,1)² = −1 while G(0,0)G(1,1) = 1, and |0⟩ + t|1⟩ has norm 1 + t² > 0 for every real t. Ordinary semiclassical (complex, many-dimensional) inner products break all three statements as well.

```lean
/-- Closed-universe overlaps are real and symmetric (no T-odd interference), each
  squared overlap equals the product of the norms, and any preparation can be
  cancelled against a nonnull one by a real-weighted superposition. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ,
    w.G a b = w.G b a ∧
    w.G a b ^ 2 = w.G a a * w.G b b ∧
    (w.G b b ≠ 0 → ∃ t : ℝ,
      w.G a a + (t : ℂ) * (w.G a b + w.G b a) + (t : ℂ) ^ 2 * w.G b b = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean Result has three clauses: G(a,b) = G(b,a); G(a,b)² = G(a,a)G(b,b); and, if G(b,b) ≠ 0, a real t that makes the quadratic vanish. The English says more than that:
  - It says "the overlap is real." Result does not state this. It only follows if you add the Hermiticity that `World.G_psd` supplies.
  - It reads extra physics into the clauses: "no time-reversal-odd interference," that complex conjugation as antiunitary time reversal "cannot tell a pair from its reverse," and that states are "perfectly in phase or out of phase."
  - It calls |a⟩ + t|b⟩ "a null state." Result only says a scalar polynomial equals zero.
  - The headline says a real superposition "can cancel any nonnull pair." Result only requires b to be nonnull.
  These additions are interpretation, not the formal claim. Given the "if unsure, NO" rule, this is NO.
- **FROM_WILD.** Result just unpacks clause (iii) of the hypothesis. That clause says the real Gram matrix has rank ≤ 1, which means every prepared state is a real multiple of one fixed vector v, so G(a,b) = r_a·r_b·‖v‖². From that, all three clauses are elementary consequences:
  - symmetry, because the product is real and symmetric;
  - G(a,b)² = G(a,a)G(b,b);
  - cancellation, with t = −r_a/r_b.
  So Result is a corollary of "the space is one-dimensional and real," worked out with 2×2 determinants. It does not use the wild physics: wormholes, the path integral, and `pert_indep` play no role. The thing that does the work is the model's definition of "real" as "Re G has rank ≤ 1," which is a modelling choice. The `notAlways` example only shows that clause (iii) is independent of clause (ii). It does not show the result tells us anything about physics. This is a restatement, not a consequence.
- **NOVELTY.** Harlow–Usatyuk–Zhao (arXiv:2501.02359, JHEP 02(2026)108) state directly that the nonperturbative Hilbert space is one-dimensional and real. A one-dimensional real space means every state is a real multiple of one state, which is immediate from what they say. No new content here.
- **Searches.** One web search: "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real states proportional." The results confirmed the "one-dimensional and real" claim. They did not directly confirm how the paper treats proportional states. I'm relying on the argument above for that, not a quote from the paper.
- **Verdict.** Not worth keeping. This is a tautological unpacking of the hypothesis's own definition.

Sources:
- [arXiv 2501.02359v2](https://arxiv.org/html/2501.02359v2)
- [JHEP 02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Quanta Magazine coverage](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
- [On observers in holographic maps, arXiv 2503.09681](https://arxiv.org/html/2503.09681v1)
