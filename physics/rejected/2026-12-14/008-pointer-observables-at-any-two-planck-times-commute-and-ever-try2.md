# Pointer observables at any two Planck times commute, and every pointer record is always sharp

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [008-pointer-observables-at-any-two-planck-times-commute-and-ever-try2.lean](008-pointer-observables-at-any-two-planck-times-commute-and-ever-try2.lean)

## Result

Take any world that satisfies 't Hooft's hypothesis. For each pointer observable `A_k` and each tick `s`, its Heisenberg-picture version is `A_k(s) = (U^s)† A_k U^s`. The result has two parts:

1. **Commutation across time.** For all ticks `s, t` and all pointer labels `k, l`, `A_k(s) A_l(t) = A_l(t) A_k(s)`. So classical records never satisfy an uncertainty relation or measurement incompatibility with each other, whether they are taken at the same Planck time or at different times.
2. **Sharp values.** At every tick the actual state `ψ(t)` is an eigenvector of every pointer observable. Every classical record has zero quantum spread in the real state of the universe.

Ordinary quantum mechanics guarantees neither part. Heisenberg operators at different times generally do not commute. A free particle's position at two different times is one example.

## How it follows from the hypothesis

1. **Orthonormal vectors span the space.** Let `B` be the matrix whose columns are the ontological states `b i`. Orthonormality gives `B†B = 1`. Because `B` is square, `BB† = 1` as well. So two matrices that agree on every `b i` are equal (`ext_basis`).
2. **Shared eigenvectors imply commutation.** Suppose `M b_i = μ_i b_i` and `N b_i = ν_i b_i` for every `i`. Then `MN` and `NM` agree on each `b_i`, so by step 1 they are equal (`comm_of_eig`).
3. **Determinism over many ticks.** Induction on `t` gives `U^t b_i = c · b_{σ^t(i)}` for some scalar `c` (`pow_step`). This uses the deterministic-step clause.
4. **Heisenberg operators keep the ontological eigenbasis.** By the pointer clause, `b_{σ^t i}` is an eigenvector of `A_k`, so `A_k U^t b_i = μ U^t b_i`. Since `U^t` is unitary, `(U^t)†U^t = 1`. Therefore `A_k(t) b_i = μ b_i` (`heis_eig`).
5. Steps 2 and 4 together give part 1 of the Result.
6. **Sharp values.** The no-superposition clause gives `ψ(t) = c b_i`. Since `b_i` is an eigenvector of `A_k`, so is `ψ(t)`. This is part 2.

The proof uses all four clauses of the hypothesis: the orthonormal basis, the permutation dynamics, the pointer eigenvectors, and the absence of superpositions.

## Why the hypothesis is needed

Without the hypothesis, the modelling assumptions allow pointer observables that do not commute. Take a qubit with `U = 1` and two pointer observables, Pauli X and Pauli Z. Both are Hermitian, so this is a valid `World`. At `s = t = 0` the Heisenberg operators are just X and Z. Their products differ: entry (0,1) of `XZ` is -1, and entry (0,1) of `ZX` is 1. So the Result fails in this world (`needs`).

```lean
/-- Heisenberg-picture pointer observable `A_k` at tick `t`: `(U^t)† A_k U^t`. -/
def heis (w : World) (t : ℕ) (k : Fin w.m) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * w.A k * w.U ^ t

/-- All pointer observables, at all pairs of Planck times, commute; and the actual state
is at every time a simultaneous eigenvector of every pointer observable. -/
def Result (w : World) : Prop :=
  (∀ (s t : ℕ) (k l : Fin w.m), heis w s k * heis w t l = heis w t l * heis w s k) ∧
  (∀ (t : ℕ) (k : Fin w.m), ∃ μ : ℂ, (w.A k).mulVec (w.ψ t) = μ • w.ψ t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says the same thing as `Result`. Part 1 is that the Heisenberg-picture pointer observables commute for every pair of ticks s, t. Part 2 is that ψ(t) is an eigenvector of every `A k`. The phrases "no uncertainty relation" and "zero quantum spread" are fair readings, since an eigenvector of a Hermitian matrix has zero variance. The English doesn't claim anything beyond what the Lean states.
- **FROM_WILD: the Result doesn't depend on the wild part.**
  - Part 1 uses only three things: an orthonormal basis, a common eigenbasis for all `A k`, and a `U` that permutes that basis up to phases. Together these say `A k` and `U` lie in one diagonal-times-permutation algebra over a shared basis. Commutation of `U^{-t} A U^t` then follows from basic linear algebra. It is a restatement of clauses 1 and 2, not a consequence of them.
  - Part 1 doesn't use the no-superposition clause at all. That clause is the "wild" part ("superposition never exists").
  - Part 2 is a one-step instantiation: ψ(t) = c·b_i, and b_i is an eigenvector, so ψ(t) is one too. The wild clause is used only in this trivial way.
  - The `needs` counterexample only shows that a common eigenbasis is required. That was already clear from clause 2 at s = t = 0.
- **NOVELTY: this is 't Hooft's own definition.** In his framework, "beables" are defined as operators with [B(t1), B(t2)] = 0 for all t1, t2, and their eigenbasis is the ontological basis. He also notes that ordinary x(t) and p(t) are not beables because [x(t), x(t')] ≠ 0. That is the same free-particle example the write-up gives as its contrast. So part 1 is the definition read backwards, and part 2 is the hypothesis's own clause 3 combined with clause 2.
- **Verdict:** not worth keeping. The proof is correct, but the Result restates the hypothesis's own definitions and adds nothing new.
- **Searches:** one query on 't Hooft's beables and commutation at all times.

Sources:
- [arXiv:1405.1548 (CAI book)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- ['t Hooft, Emergence of QM, FFP11 2010](https://webspace.science.uu.nl/~hooft101/gthpub/FFP11_2010.pdf)
- [CAI axioms, Sendai 2015](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [arXiv:0908.3408](https://arxiv.org/pdf/0908.3408)
- [Springer CAI book](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
