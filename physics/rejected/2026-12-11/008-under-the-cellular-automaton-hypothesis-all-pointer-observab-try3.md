# Under the cellular-automaton hypothesis, all pointer observables commute at all times

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [008-under-the-cellular-automaton-hypothesis-all-pointer-observab-try3.lean](008-under-the-cellular-automaton-hypothesis-all-pointer-observab-try3.lean)

## Result

Define the Heisenberg-picture observable after `s` Planck steps as `A(s) = (U^s)† A U^s`. The Result says that for any two pointer observables `A_k`, `A_l` and any two times `s`, `s'`, the operators `A_k(s)` and `A_l(s')` commute.

What this means physically:
- Every classically recorded quantity is a quantum non-demolition observable for the Planck-step dynamics.
- No uncertainty relation links any two recorded quantities, at the same time or at different times.
- So no pointer quantity can behave like the position of a free particle. In ordinary quantum mechanics that position satisfies `[x(t), x(0)] = -iħt/m`, which is not zero.

## How it follows from the hypothesis

1. Put the ontological states `b_i` as the columns of a matrix `B`. Orthonormality gives `B†B = 1` (`basisMat_star_mul`). Because `B` is square, this also gives `BB† = 1` (`right_inv_of_left_inv`).
2. Determinism: by induction on `s`, `U^s b_i` is a multiple of some ontological state `b_j` (`pow_mulVec_basis`).
3. Definite pointer values: `A_k b_j = μ b_j` for some `μ`. By step 2, this gives `A_k U^s b_i = μ U^s b_i`. Since `U^s` is unitary, `(U^s)†U^s = 1`, so `A_k(s) b_i = μ b_i`. Every ontological state is therefore an eigenvector of every Heisenberg-picture pointer observable (`heis_eig`).
4. Any matrix `M` that has every `b_i` as an eigenvector satisfies `MB = BD` with `D` diagonal. Using `BB† = 1`, this gives `M = B D B†` (`eq_diag`).
5. Two matrices of the form `B D B†` and `B D' B†` multiply to `B (DD') B†`, because `B†B = 1`. Diagonal matrices commute, so the two matrices commute (`conj_diag_mul`, `conj_diag_comm`).

Only two parts of the hypothesis are used: the deterministic ontological basis and the definiteness of pointer values on it. The clause that the real state is never a superposition is not used.

## Why the hypothesis is needed

In a general `World` the result fails. Take a qubit with `U = 1` and two pointer observables, Pauli-X and Pauli-Z. At `s = s' = 0` the Result would need `XZ = ZX`. That is false: the (0,1) entries are `-1` and `1`. Ordinary quantum mechanics routinely allows recorded quantities that do not commute, at one time or across times. The hypothesis rules this out.

```lean
/-- Heisenberg-picture observable after `s` Planck steps: `(U^s)† X U^s`. -/
def heis (w : World) (s : ℕ) (X : Matrix (Fin w.n) (Fin w.n) ℂ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ s) * X * w.U ^ s

/-- All pointer observables, evolved to arbitrary times, commute with each other. -/
def Result (w : World) : Prop :=
  ∀ (s s' : ℕ) (k l : Fin w.m),
    heis w s (w.A k) * heis w s' (w.A l) = heis w s' (w.A l) * heis w s (w.A k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says that for all s, s', k, l, the Heisenberg-evolved pointer observables commute. The headline English claim says exactly that. Two extra glosses go a little further than Result: "QND for the Planck-step dynamics" and the free-particle remark `[x(t),x(0)] ≠ 0`, which is only an illustration. Both are plain readings of the commutation statement and add no new content, so I accept the match. Read narrowly, though, "no uncertainty relation" only means the commutator-based Robertson bound is trivial.
- **FROM_WILD: NO.** The proof never uses the wild part, which is clause 3 ("superposition never exists in reality"). The write-up says so itself. What it does use is clauses 1–2: there is an orthonormal basis that U permutes up to phases, and every A_k is diagonal in that basis. Given that, U^s permutes the basis too. Each A_k(s) is then diagonal in the same basis, and diagonal matrices commute. This is basic linear algebra about operators that share an eigenbasis. Clauses 1–2 are essentially 't Hooft's *definition* of beables and of an ontological basis, so the Result restates the setup. It is not a consequence of the physical claim that the universe is an automaton. In fact it holds for any finite permutation-up-to-phase dynamics with observables that are diagonal in the permuted basis. That is a mathematical property of the chosen model class and says nothing about reality being classical.
- **NOVELTY: KNOWN.** 't Hooft states this himself. In the CAI book (arXiv:1405.1548, §2.1.1), beables "must commute with one another, always, at all times". In FFP11 (2010) he writes `[B(t1), B(t2)] = 0` explicitly. He also uses the same counterexample as the write-up, saying x and p are not beables because `[x(t),x(t')] ≠ 0`. So both the Result and the motivation for it appear in the source. A slightly new framing is to call *pointer* observables beables, but 't Hooft already says classical/macroscopic observables are beables, so that adds nothing.
- **Verdict:** not worth keeping. It is a known definitional consequence of the model and does not depend on the wild part of the hypothesis.
- Search: "'t Hooft beables commute with each other at all times cellular automaton interpretation" (standard).

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- ['t Hooft, FFP11 2010](https://webspace.science.uu.nl/~hooft101/gthpub/FFP11_2010.pdf)
- [CAI axioms 2015 Sendai](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [Springer CAI book PDF](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
