# In a closed universe every Bargmann invariant is nonnegative, so no loop of preparations has a geometric phase

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [022-in-a-closed-universe-every-bargmann-invariant-is-nonnegative-try2.lean](022-in-a-closed-universe-every-bargmann-invariant-is-nonnegative-try2.lean)

## Result
Take any closed loop of closed-universe preparations a₀ → a₁ → … → aₙ → a₀ and form the Bargmann invariant

Δ(a₀; a₁,…,aₙ) = G(a₀,a₁) G(a₁,a₂) ⋯ G(aₙ₋₁,aₙ) G(aₙ,a₀).

This is the gauge-invariant quantity whose phase is the Pancharatnam–Berry geometric phase of the loop. It can be measured by interferometry. The result is that, for the nonperturbative inner product, Δ is a nonnegative real number for every loop of every length. So no cyclic interference experiment among closed-universe preparations can show a geometric phase. Generic quantum systems do have nonzero geometric phases, and so does the perturbative description, which has infinitely many independent states.

## How it follows from the hypothesis
1. **Rank of a submatrix.** Any 2×2 submatrix of a Gram matrix (any rows, any columns) has rank at most that of the matrix. It equals S·M·T for 0/1 selection matrices S and T. (`rank_sub_le`)
2. **All 2×2 minors vanish, including non-principal ones.** Use the family (a,b,c,d). The submatrix with rows (a,b) and columns (c,d) has rank ≤ 1 by clause (ii), so it is not invertible and its determinant is 0. That gives G(a,c)G(b,d) = G(a,d)G(b,c). (`minor_zero`)
3. **Diagonal positivity.** Positive semidefiniteness of the 1×1 Gram matrix gives G(a,a) ≥ 0. (`diag_nonneg`)
4. **Telescoping the chain.** Apply step 2 with (a,b,c,d) = (x,y,y,z): G(x,y)G(y,z) = G(x,z)G(y,y). By induction on the path, the open chain from x through y₁,…,yₙ closed onto z equals G(x,z)·∏ G(yᵢ,yᵢ). (`chain_eq`)
5. **Closing the loop.** Set z = x. Then Δ = G(x,x)·∏ G(yᵢ,yᵢ), a product of nonnegative reals, so it is nonnegative. (`diagProd_nonneg`, `main`)

## Why the hypothesis is needed
Positive semidefiniteness alone allows geometric phases. In the world `needs`, the nonperturbative inner product is that of three qubit states (1,0), (1,1), (1,i), which is a legitimate PSD kernel of rank 2. The loop 0 → 1 → 2 → 0 has Δ = 1 − i, whose phase is −π/4. One-dimensionality (clause ii) is what forces every non-principal minor to vanish, and that is what collapses every loop to a product of norms. The result does not just restate the hypothesis. An infinite orthonormal family (G = Kronecker delta) satisfies Result but breaks one-dimensionality, so Result is strictly weaker than the hypothesis and not equivalent to it.

```lean
open scoped ComplexOrder

/-- Open chain of overlaps x → y₁ → y₂ → ⋯ along a list of preparations. -/
def chain (K : ℕ → ℕ → ℂ) : ℕ → List ℕ → ℂ
  | _, [] => 1
  | x, y :: l => K x y * chain K y l

/-- Last preparation visited by the chain. -/
def endpt : ℕ → List ℕ → ℕ
  | x, [] => x
  | _, y :: l => endpt y l

/-- Bargmann invariant of the closed loop x → y₁ → ⋯ → yₙ → x. -/
def bargmann (K : ℕ → ℕ → ℂ) (x : ℕ) (l : List ℕ) : ℂ :=
  chain K x l * K (endpt x l) x

/-- Every Bargmann invariant of nonperturbative closed-universe overlaps is a
  nonnegative real number: no loop of preparations carries a geometric phase. -/
def Result (w : World) : Prop :=
  ∀ (x : ℕ) (l : List ℕ), 0 ≤ bargmann w.G x l
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** Result says that for every x and every list l, 0 ≤ G(x,y₁)⋯G(yₙ,x) in ComplexOrder. That means every loop's Bargmann invariant is a nonnegative real number, which is what the English headline claims. The extra English remarks (interferometry, the `needs` counterexample, Result being strictly weaker than the Hypothesis) are commentary and don't widen the formal claim. One small point: when Δ = 0 the phase is undefined, not zero. "No geometric phase" is a slight overstatement, but it's harmless.

**Not from the wild part.** The proof uses only the modelling assumption that G is PSD (diagonal ≥ 0) and clause (ii), that every Gram matrix has rank ≤ 1. A PSD kernel of rank ≤ 1 factors as G(a,b) = v_a·conj(v_b). So Δ = ∏|v_{aᵢ}|² ≥ 0, which is just the textbook fact that every state in a one-dimensional Hilbert space lies on the same ray. Pancharatnam–Berry phases need projective space of dimension ≥ 1, i.e. Hilbert space dimension ≥ 2. So the Result is an immediate special case of "dim ≤ 1", repackaged.

The part of the Hypothesis that is actually distinctive is clause (iii), "the space is real", and the proof never uses it. The `notAlways` world (phaseVec, with states 1 and i) fails the Hypothesis but satisfies Result: every Δ there is a product of |1|² and |i|² terms, so it is ≥ 0. Clause (i), nonzero, is also unused. The physics, meaning the wormhole and path-integral reasons why dim = 1, enters only as an assumed rank bound. The Lean proof verifies a linear-algebra lemma, not a consequence of quantum gravity.

**Novelty.** Saying that Bargmann invariants of a rank-one Gram matrix are nonnegative is standard. It's in the Bargmann-invariant and geometric-phase literature (Rabei–Arvind–Simon–Mukunda; Mukunda et al.), and it follows from the definition of the invariant. Applying it to the closed-universe setting adds nothing beyond "one state ⇒ no phases", which Harlow–Usatyuk–Zhao's "no possibilities whatever" already implies. My search turned up no paper that states this specific corollary, but it is trivially implied.

**Verdict:** not worth keeping. It's a restatement of rank ≤ 1, and it skips the "real" clause, which is the only non-trivial part of the Hypothesis.

Sources:
- [Bargmann Invariants and Geometric Phases – a Generalised Connection (quant-ph/9907080)](https://arxiv.org/abs/quant-ph/9907080)
- [Geometric phases for finite-dimensional systems – the roles of Bargmann invariants (1908.03325)](https://ar5iv.labs.arxiv.org/html/1908.03325)
- [Harlow–Usatyuk–Zhao, 2501.02359](https://arxiv.org/abs/2501.02359)
