# In a one-state closed universe, every loop of overlaps between prepared states equals the product of their norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [022-in-a-one-state-closed-universe-every-loop-of-overlaps-betwee-try2.lean](022-in-a-one-state-closed-universe-every-loop-of-overlaps-betwee-try2.lean)

## Result

Take any closed chain of closed-universe preparations a → c₁ → c₂ → … → cₙ → a. Multiply the nonperturbative overlaps around the loop:

G(a,c₁) G(c₁,c₂) ⋯ G(cₙ,a).

This product is the Bargmann invariant of the loop. It always equals G(a,a) G(c₁,c₁) ⋯ G(cₙ,cₙ), the product of the norms of the states the loop visits.

`G_psd` makes every norm G(c,c) a nonnegative real number. So the loop product is also real and nonnegative, for loops of any length. The path integral therefore produces no geometric (Pancharatnam/Berry) phase around any cycle of preparations, not even a sign of −1. For n = 1 the result says that every pair of states saturates Cauchy–Schwarz.

The claim concerns cycles of three or more states, and pairwise data cannot settle it. Take three states whose pairwise overlaps all have modulus √(G(a,a)G(b,b)) but whose phases around the triangle do not cancel. Every 2×2 principal minor of their Gram matrix vanishes, yet the loop product carries a nonzero phase. The hypothesis rules out such a phase only through the non-principal minors of 3-state Gram matrices.

## How it follows from the hypothesis

1. **Three states.** Take any preparations a, c, b and their 3×3 Gram matrix A, the matrix of G on (a, c, b). Clause (ii) of the hypothesis gives rank A ≤ 1.
2. **Non-principal minor.** Let M = [[G(a,c), G(a,b)], [G(c,c), G(c,b)]], built from rows (a, c) and columns (c, b) of A. It can be written as M = P·A·Q, where P and Q are 0/1 selection matrices. So rank M ≤ rank A ≤ 1.
3. **Exchange identity.** If det M were nonzero, M would be invertible and so have rank 2, which is impossible. So det M = 0, which means G(a,c)G(c,b) = G(a,b)G(c,c) for all a, b, c. In words, inserting an intermediate state c into an overlap is the same as multiplying the overlap by the norm of c.
4. **Induction along the chain.** Let pathAmp be the product of overlaps along the open chain a → c₁ → … → cₙ → b. Step 3 rewrites the first two links G(a,c₁)G(c₁,·) as G(a,·)G(c₁,c₁). Induction on n then shows the chain product equals G(a,b) times the product of the norms G(cᵢ,cᵢ).
5. **Close the loop.** Setting b = a gives the Result.

## Why the hypothesis is needed

Consider a world whose nonperturbative space is two-dimensional. Preparation 0 maps to the basis state e₀, preparation 1 maps to e₁, and every later preparation maps to the zero vector. This G is the feature kernel of basis vectors, so it is positive semidefinite, and the perturbative sector is the Kronecker kernel. In this world the loop 0 → 1 → 0 has overlap product G(0,1)G(1,0) = 0, while its norm product is G(0,0)G(1,1) = 1. Once the space has more than one dimension, orthogonal states, and more generally states with a nontrivial geometric phase, become possible. The rank-one clause is exactly what forbids them.

```lean
/-- Product of nonperturbative overlaps along the chain of preparations
  `a → c₁ → ⋯ → cₙ → b`, i.e. `G a c₁ * G c₁ c₂ * ⋯ * G cₙ b`. -/
def pathAmp (G : ℕ → ℕ → ℂ) : ℕ → List ℕ → ℕ → ℂ
  | a, [], b => G a b
  | a, c :: l, b => G a c * pathAmp G c l b

/-- Around every closed loop of prepared closed-universe states, the product of
  nonperturbative overlaps (the Bargmann invariant) equals the product of the norms
  of the states visited: no geometric phase arises along any cycle. -/
def Result (w : World) : Prop :=
  ∀ (a : ℕ) (l : List ℕ),
    pathAmp w.G a l a = w.G a a * (l.map fun c => w.G c c).prod
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO):** The central identity in the English, loop product = G(a,a)·∏G(cᵢ,cᵢ), does match `Result`. The English then goes further than `Result` in three ways:
  - It adds new claims: that the product is real and nonnegative, and that there is "no geometric (Pancharatnam/Berry) phase … not even a sign of −1". These follow easily from `G_psd`, but `Result` does not state them.
  - It contradicts itself. It says "the claim concerns cycles of three or more states" and also offers the n = 1 (two-state) case as an instance.
  - It says the rank-1 clause is "exactly what forbids" orthogonal or phased states. That is a converse-style claim `Result` does not contain, and it isn't true as stated: the Result can hold without rank ≤ 1. For example, if G(1,1) = 0 then G(a,1) = 0 for every a (by PSD), and the loop identity holds trivially even though state 1 is null.
- **FROM_WILD (NO):** The proof uses only clause (ii), Gram rank ≤ 1. Clause (iii), "real", is the more distinctive part of Harlow–Usatyuk–Zhao (HUZ) and is never used. A PSD Hermitian kernel of rank ≤ 1 factors as G(a,b) = v_a·conj(v_b), which is standard linear algebra. Once it factors, every Bargmann product around a loop is automatically ∏|v_cᵢ|². Stripped of the gravity framing, the Result says: "in a Hilbert space of dimension ≤ 1, all states are collinear, so Bargmann invariants have no phase." That holds in any one-dimensional Hilbert space and has nothing to do with gravity, wormholes or the path integral. The physics hypothesis is only a label on a rank-1 kernel; it is a direct restatement or special case of dim ≤ 1. Saying a one-dimensional space carries no Pancharatnam phase is empty. It just says there is only one ray.
- **NOVELTY (KNOWN):** It is standard that Bargmann invariants are defined on rays and that their phases measure non-collinearity. In a one-ray space this is immediate. Searched "Bargmann invariant rank one Gram matrix closed universe one-dimensional Hilbert space geometric phase". The search found standard Bargmann/geometric-phase literature (Mukunda et al.; recent work on which invariants pure-state Gram matrices can realise). No paper states this exact identity, which is expected because it is too trivial to publish. The HUZ paper (arXiv:2501.02359) already states that the Hilbert space is one-dimensional, so all states are proportional, and this Result is an immediate consequence of that.
- **Verdict:** Don't keep it. It is a decorative consequence of "dim = 1" and makes no use of the "real" claim, which is the interesting one.

Sources:
- [arXiv:2501.02359 (HUZ)](https://arxiv.org/abs/2501.02359)
- [Bargmann invariants and off-diagonal geometric phases, quant-ph/0107006](https://ar5iv.labs.arxiv.org/html/quant-ph/0107006)
- [Geometric phases for finite-dimensional systems – roles of Bargmann invariants, arXiv:1908.03325](https://ar5iv.labs.arxiv.org/html/1908.03325)
- [arXiv:2506.17132](https://arxiv.org/abs/2506.17132)
- [arXiv:2601.01858](https://arxiv.org/pdf/2601.01858)
