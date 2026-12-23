# In a cellular-automaton world, pointer observables commute at all times and every pointer reading is sharp

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [008-in-a-cellular-automaton-world-pointer-observables-commute-at-try3.lean](008-in-a-cellular-automaton-world-pointer-observables-commute-at-try3.lean)

## Result
Write `A_k(s) = (U^s)† A_k U^s` for pointer observable `k` in the Heisenberg picture at tick `s`. If the hypothesis holds, two things follow:

1. **Commutation at all times.** For every pair of pointer observables `k, l` and every pair of times `s, t`, `[A_k(s), A_l(t)] = 0`. Classical records taken at different times are never complementary. Measuring A at time s does not disturb B at time t, and measuring B at time t does not disturb A at time s.
2. **Sharp readings.** At every tick `t`, the actual state `ψ_t` is a common eigenvector of every Heisenberg-picture pointer observable `A_k(s)`, at every time `s`, past or future. So the present state fixes every pointer reading in the whole history with zero quantum spread. Born-rule randomness never shows up in the records.

Neither part is assumed. The hypothesis says only two things here: each pointer observable is diagonal in the ontological basis at time 0, and one step of `U` permutes that basis up to phases. Nothing in `World` says that observables at different times commute. Generic unitary dynamics breaks this even for a single observable taken at two different times.

## How it follows from the hypothesis
1. **Basis lemma (`eq_of_basis`).** Put the ontological vectors into the columns of a matrix `P`. Orthonormality says `P†P = 1`. A square matrix with a left inverse is invertible, and the left inverse is also a right inverse, so `PP† = 1`. So two matrices that agree on every `b i` are equal.
2. **Eigenvectors give commutation (`comm_of_eig`).** If every `b i` is an eigenvector of both `M` and `N`, then `MN b_i = νμ b_i = NM b_i`. By step 1, `MN = NM`.
3. **One step keeps the eigenbasis (`conj_eig`).** Start from `U b_i = c b_{σ i}` with `|c| = 1`. Unitarity (`U†U = 1`) gives `U† b_{σ i} = c⁻¹ b_i`. Now suppose `M b_{σ i} = μ b_{σ i}`. Then `U†MU b_i = c μ c⁻¹ b_i = μ b_i`. So every `b i` is an eigenvector of `U†MU`, and its eigenvalues are those of `M` reordered by `σ`. This step uses condition 1 (determinism).
4. **Induction on time (`heis_eig`).** Since `A_k(t+1) = U† A_k(t) U`, step 3 shows by induction that every `A_k(t)` is diagonal in the ontological basis. The base case is condition 2.
5. **Part 1 of the Result.** Apply step 2 to `A_k(s)` and `A_l(t)`.
6. **Part 2 of the Result.** By condition 3, `ψ_t = c b_i`. By step 4, `A_k(s) b_i = μ b_i`. So `A_k(s) ψ_t = μ ψ_t`.

## Why the hypothesis is needed
Ordinary quantum mechanics allows pointer quantities that do not commute. Take a qubit with trivial dynamics `U = 1`, the state `|0⟩`, and two pointer observables, Pauli-X and Pauli-Z. Both are Hermitian, so this is a valid `World`. But `XZ ≠ ZX`: their (0,1) entries are `-1` and `+1`. So part 1 of the Result already fails at `s = t = 0`.

Each pointer observable on its own is diagonal in some basis at time 0. The hypothesis is what puts all of them into one shared basis and keeps them there under the dynamics at every tick. Conditions 1 and 2 produce this shared, time-stable basis. Condition 3 then turns it into dispersion-free readings for the actual state.

```lean
/-- Pointer observable `k` in the Heisenberg picture at tick `t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * w.A k * w.U ^ t

/-- (1) pointer observables commute at all pairs of times;
(2) the actual state at every tick is a common eigenvector of every pointer
observable at every time (zero dispersion for every record in the history). -/
def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s t : ℕ), heis w k s * heis w l t = heis w l t * heis w k s) ∧
  (∀ (k : Fin w.m) (s t : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Parts (1) and (2) of the English say what `Result` says: Heisenberg-picture pointer observables commute at every pair of ticks, and `ψ t` is a common eigenvector of every `heis w k s`. Some of the commentary goes further than the formal statement. "Measuring A at s does not disturb B at t" and "Born-rule randomness never shows up in the records" are physical readings of commutation and zero dispersion, not separate claims. I'm counting them as interpretation, not as overreach. I'd cut "Born-rule randomness never shows up," though. Zero dispersion in this finite closed model says nothing about how Born-rule statistics arise when an observer doesn't know which ontological state is actual. That is exactly where 't Hooft puts the probabilities.
- **FROM_WILD.** This is just the hypothesis unpacked. Conditions 1 and 2 say the pointer observables are diagonal in one shared orthonormal basis, and that U permutes that basis up to phases. It's elementary linear algebra that conjugating by a phase-permutation keeps those observables diagonal in that basis, and that diagonal matrices commute. Condition 3 says ψ_t is one basis vector (up to phase), so it is an eigenvector of every diagonal operator. In 't Hooft's framework, "operators diagonal in the ontological basis and evolving by permutation" is the definition of a beable. The Result is that definition run through basic linear algebra.
  - The "wild" content (no real superposition, Planck-scale determinism) contributes nothing beyond these assumptions.
  - Part 2 is close to a direct restatement of conditions 2 and 3.
  - The "why the hypothesis is needed" example (non-commuting X and Z) only shows that a bare `World` doesn't imply the Result. It doesn't show that the physics of the hypothesis is doing any work.
- **NOVELTY.** 't Hooft states this himself in the source monograph (arXiv:1405.1548): beables are diagonal in the ontological basis, and they commute with one another at all times and at all spacetime points. Quantum fields satisfy that only outside the light cone, which is why he says they are not beables. His 2015 slides say the same thing and also admit that nobody knows how to construct an ontic basis for a given quantum theory. The CAI simply assumes one exists. Search: "'t Hooft beables commute at all times ontological basis cellular automaton interpretation".
- **Verdict.** Not worth keeping. It's a correct and checked formalisation of a definitional consequence already in the source. It's a reasonable sanity lemma, but it isn't a result.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- [CAI axioms 2015 Sendai](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [Probability theory as a physical theory points to superdeterminism (arXiv:1811.10992)](https://arxiv.org/pdf/1811.10992)
- [arXiv:2306.09885](https://web3.arxiv.org/pdf/2306.09885)
