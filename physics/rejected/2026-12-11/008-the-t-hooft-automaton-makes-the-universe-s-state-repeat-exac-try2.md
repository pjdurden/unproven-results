# The 't Hooft automaton makes the universe's state repeat exactly, with period at most the Hilbert-space dimension

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [008-the-t-hooft-automaton-makes-the-universe-s-state-repeat-exac-try2.lean](008-the-t-hooft-automaton-makes-the-universe-s-state-repeat-exac-try2.lean)

## Result
Take any world where the cellular-automaton hypothesis holds. Its actual quantum state comes back exactly, up to a global phase. There is a period T with 1 ≤ T ≤ n, where n is the Hilbert-space dimension, and a unit phase c such that ψ(t+T) = c·ψ(t) at every tick t. The whole history repeats with a period of at most n Planck ticks.

Ordinary finite-dimensional quantum mechanics does not give this. A unitary has eigenphases e^{iθ_k}, so ψ(t) is in general only quasi-periodic. Recurrence of the Poincaré type then brings the state close to where it started, but not exactly back. An exact return needs eigenphases that happen to be commensurate, and even then the period can be much longer than n.

## How it follows from the hypothesis
1. **The state starts in one ontological state.** The no-superposition clause at t = 0 gives ψ(0) = c₀·b(i₀) with |c₀| = 1.
2. **It follows the automaton (lemma `orbit`).** Induction on t. The deterministic-step clause gives U·b(j) = d·b(σ j) with |d| = 1, and the dynamics give ψ(t+1) = U·ψ(t). Together these give ψ(t) = c_t·b(σ^t i₀) with |c_t| = 1 for every t. So the real state moves along one orbit of the permutation σ.
3. **The orbit closes within n steps (lemma `perm_return`).** The n+1 points σ^0 i₀, …, σ^n i₀ lie in a set of size n. By pigeonhole, σ^a i₀ = σ^b i₀ for some a < b ≤ n. Because σ^a is injective, σ^(b−a) i₀ = i₀. So T = b − a satisfies 1 ≤ T ≤ n.
4. **The state revives exactly.** Steps 2 and 3 give ψ(T) = c_T·b(i₀) = (c_T/c₀)·ψ(0). The phase c = c_T/c₀ has modulus 1. This uses c₀ ≠ 0.
5. **The revival repeats at every tick.** Induction on t, using that U is linear: ψ(t+1+T) = U·ψ(t+T) = U·(c·ψ(t)) = c·ψ(t+1).

Determinism alone does not give the bound T ≤ n; the no-superposition clause is needed too. Suppose the state were a real superposition of ontological states on different cycles of σ, for example cycles of length 2 and 3 with n = 5. Its period would be the lcm of the cycle lengths, here 6, which is more than n. In general that lcm can grow like Landau's function, about e^{√(n log n)}. Keeping the state on a single orbit is what brings the period down to at most n.

## Why the hypothesis is needed
`needs` builds a valid quantum world where Result fails:
- n = 2, with the unitary U = diag(1, i);
- ψ(t) = (3/5, (4/5)·iᵗ), which is normalised because 9/25 + 16/25 = 1;
- no pointer observables.

Suppose the state revived with period T equal to 1 or 2. The first component forces c = 1. The second component then forces iᵀ = 1. But i ≠ 1, and i² = −1 ≠ 1. The state is a real superposition of two energy eigenstates and its true period is 4, which is more than n.

```lean
/-- Exact quantum revival: the actual state of the universe repeats, up to a global phase,
with some period `T` between `1` and the Hilbert-space dimension `n`. -/
def Result (w : World) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ T ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + T) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- Match: the English headline and Result say the same thing. Result states that some T with 1 ≤ T ≤ n and some phase c with |c| = 1 give ψ(t+T) = c·ψ(t) for all t. The other English statements are context, not part of the claim. One is that ordinary quantum mechanics only gives quasi-periodic motion. Another is the Landau-function aside. These are true and are backed up by `needs`. A minor issue is that "period at most n" really means "some period T ≤ n", not necessarily the smallest one, but Result says the same thing.
- From wild: this is a restatement. The Lean Hypothesis already says the real state is always a single basis vector up to a phase, and that U permutes those basis vectors. That is a finite deterministic state machine with n states. The Result is then just pigeonhole: an orbit of a permutation of n points closes within n steps. That is first-year mathematics. The bound and the exact return come mostly from two things that are not the wild part. One is the modelling assumption of a finite-dimensional Hilbert space. The other is a strong formal reading of "no superposition", which here means the real state is a single ontological vector at every tick. 't Hooft's actual proposal concerns a very large or infinite lattice with no realistic recurrence. So for the real universe the result is only an artefact of finite n, and it tells us nothing physical. "Finite deterministic systems recur exactly" has been known since Poincaré and from finite automata theory.
- Novelty: 't Hooft's own book covers this. The "cogwheel" model is a permutation of N ontological states, and he calls it "the universal description of any system that is periodic with a period of N steps in time". It has the equally spaced spectrum E_k = 2πk/(NΔt). A periodic orbit with period at most the number of states is the starting example of the CA interpretation, not a new consequence of it. Search used: "'t Hooft cogwheel model periodic automaton period N energy spectrum cellular automaton interpretation".
- Verdict: don't keep it. The proof is correct, but the result is trivial and already known.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [Springer, CAI book Ch. 2.1, Basic Structure of Deterministic Models](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [Springer, CAI book Ch. 12](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [Springer, CAI book Ch. 13](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_13)
