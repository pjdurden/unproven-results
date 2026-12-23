# Classical pointer readings at any two times commute

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [008-classical-pointer-readings-at-any-two-times-commute-try1.lean](008-classical-pointer-readings-at-any-two-times-commute-try1.lean)

## Result

Write the Heisenberg-picture pointer observable at tick t as A_k(t) = (U†)^t A_k U^t. Then for every pair of pointer observables k, l and every pair of ticks s, t:

A_k(s) A_l(t) = A_l(t) A_k(s).

The hypothesis forces more than commuting classical quantities at one instant. It makes every recorded quantity commute with every other recorded quantity, at every pair of times. So all pointer readings, taken at any times and in any order, come from one joint probability distribution. Recorded histories show no complementarity and no dependence on the order of readings. Ordinary quantum mechanics breaks this even for a single spin, because σx and σz at the same time do not commute.

## How it follows from the hypothesis

1. Unitarity gives U†U = 1 (`ustar`).
2. Put the ontological vectors b i into the columns of a matrix B (`colMat`). Orthonormality says B†B = 1 (`basis_left`). B is square, so B is invertible with inverse B†, which gives BB† = 1 (`basis_inv`).
3. Suppose every b i is an eigenvector of both M and N. Then MN and NM send each b i to the same multiple of b i, so MN·B = NM·B. Multiplying on the right by B† gives MN = NM (`commute_of_eig`).
4. Determinism says U b i = c b(σ i). Suppose M b(σ i) = μ b(σ i). Then U†MU b i = μ U†(c b(σ i)) = μ U†U b i = μ b i. So one Heisenberg step keeps every b i an eigenvector (`conj_eig`).
5. A_k(0) = A_k (`heis_zero`) and A_k(t+1) = U† A_k(t) U (`heis_succ`). Induction on t, starting from the fact that pointer observables have definite values on ontological states, shows that every b i is an eigenvector of A_k(t) for every t (`heis_eig`).
6. Apply step 3 to A_k(s) and A_l(t) (`main`).

## Why the hypothesis is needed

Take a qubit with U = 1 and two pointer observables, σx and σz. Every World axiom holds. At s = t = 0 the Heisenberg observables are just σx and σz. The (0,1) entry of σxσz is -1 and the (0,1) entry of σzσx is 1, so they do not commute (`sx_sz_ne`, `needs`). The hypothesis rules this out because it forces all pointer observables, at all times, to be diagonal in one basis that the dynamics only permutes.

```lean
/-- Heisenberg-picture observable after `t` elementary ticks: `(U†)^t M U^t`. -/
def heis (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) (t : ℕ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star w.U ^ t * M * w.U ^ t

/-- Every pointer observable at every tick commutes with every pointer observable at every tick. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ s t : ℕ,
    heis w (w.A k) s * heis w (w.A l) t = heis w (w.A l) t * heis w (w.A k) s
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline formula (for every k, l, s, t, A_k(s) and A_l(t) commute, with A_k(t) = (U†)^t A_k U^t) is exactly `Result`. But the English goes further than the Lean statement. It says all pointer readings "come from one joint probability distribution", that recorded histories show "no complementarity and no dependence on the order of readings", and it contrasts this with ordinary quantum mechanics. `Result` only says certain matrices commute. It says nothing about measurement statistics, histories, or what sequential readings do to the state. You can motivate those claims from commutation, but they are not what Lean checked. Since the rule is "if unsure, answer NO", this is NO.
- **FROM_WILD:** The wild part of the hypothesis is condition 3: the real state is never a superposition. The proof never uses it. It uses only conditions 1 and 2: there is an orthonormal basis that U maps to itself up to phases and a permutation, and every pointer observable is diagonal in that basis. What follows is basic linear algebra. Matrices diagonal in one basis commute, and conjugating by a unitary that permutes that basis keeps them diagonal in it. Conditions 1 and 2 already say that the A_k are diagonal in a basis the dynamics permutes, so `Result` is close to a restatement of them. The "Why the hypothesis is needed" counterexample (σx and σz with U = 1) only shows that the World axioms alone don't give the result. It doesn't show that the wild claim is doing any work.
- **NOVELTY:** Searched "'t Hooft beables commute at all times ontological basis cellular automaton interpretation". In 't Hooft's framework, *beables* are defined as operators that commute with each other at all times, and the ontological basis is their shared eigenbasis. He points out that ordinary operators such as position and momentum fail this at different times. So `Result` amounts to saying "pointer observables are beables". That is how the cellular-automaton interpretation (CAI) is set up, not a new consequence of it. Sources: [arXiv:1405.1548](https://arxiv.org/pdf/1405.1548), [CAI axioms (Sendai 2015)](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf), [arXiv:1711.00324](https://arxiv.org/pdf/1711.00324), [FFP11 2010](https://webspace.science.uu.nl/~hooft101/gthpub/FFP11_2010.pdf), [arXiv:0908.3408](https://arxiv.org/pdf/0908.3408), [Springer book](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf).
- **Verdict:** Not worth keeping. It restates the definition of beables, the wild assumption is never used, and the English claims more than the Lean result.
