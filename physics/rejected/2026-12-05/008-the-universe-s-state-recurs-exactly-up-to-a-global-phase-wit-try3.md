# The universe's state recurs exactly, up to a global phase, within dim H Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [008-the-universe-s-state-recurs-exactly-up-to-a-global-phase-wit-try3.lean](008-the-universe-s-state-recurs-exactly-up-to-a-global-phase-wit-try3.lean)

## Result

Let n be the dimension of the world's Hilbert space. Then there is a period p with 1 ≤ p ≤ n and a phase c with |c| = 1 such that

ψ(t + p) = c · ψ(t) for every tick t.

The whole history of the universe is exactly periodic up to an unobservable global phase, and the period is at most the dimension of the state space. So every expectation value ⟨ψ(t)|O|ψ(t)⟩, for every observable O, is exactly periodic in time.

In ordinary unitary quantum mechanics this usually fails. Take a superposition of energy eigenstates whose phases are incommensurate. It comes back only approximately (Poincaré quasi-recurrence), never exactly. Even when the phases are commensurate, the period can be much longer than n.

## How it follows from the hypothesis

1. **Propagation (`shift`).** Induction on s gives ψ(s + t) = U^s ψ(t).
2. **Unitary cancellation (`cancel_unitary`).** U^s is unitary, so (U^s)† U^s = 1. Hence U^s x = U^s y implies x = y.
3. **One recurrence holds at all times (`recur`).** Suppose ψ(s + p) = c ψ(s). Step 1 rewrites this as U^s ψ(p) = U^s (c ψ(0)). Step 2 then gives ψ(p) = c ψ(0). Applying U^t and step 1 again gives ψ(t + p) = c ψ(t) for every t.
4. **No superposition leaves only finitely many possible states (`main`).** Clause 3 of the hypothesis gives, for each t, a label idx(t) ∈ Fin n and a phase c(t) with ψ(t) = c(t) b_{idx(t)}. Each c(t) is nonzero because |c(t)| = 1.
5. **Pigeonhole.** The n + 1 ticks 0, …, n map to only n labels, so two ticks a < d ≤ n share a label. Then ψ(d) = (c(d)/c(a)) ψ(a), and |c(d)/c(a)| = 1.
6. **Conclusion.** Step 3 with s = a and p = d − a, so that 0 < p ≤ n, gives the result.

## Why the hypothesis is needed

The counterexample `wd` has n = 2, U = diag(1, i), ψ(0) = (3/5, 4/5) and no pointer observables. U is already a permutation with phases in the standard basis, and clause 2 holds trivially. So the deterministic-automaton clause and the definite-pointer clause both hold. Only clause 3 fails: the actual state is a genuine superposition.

Then ψ(1) = (3/5, 4i/5) and ψ(2) = (3/5, −4/5). Neither is a phase multiple of ψ(0), so no p ≤ 2 works. The true period is 4, which is larger than n. The recurrence within n ticks therefore comes specifically from the claim that superpositions are never the real state.

```lean
/-- The actual state of the universe recurs exactly, up to a global phase, with a
period `p` between `1` and the Hilbert-space dimension `n`. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and formula match `Result` exactly: there exist p with 0 < p ≤ n and c with |c| = 1 such that ψ(t+p) = c·ψ(t) for every t. The claim that expectation values are periodic is a direct consequence and adds nothing beyond `Result`. The "ordinary QM usually fails" remarks and the counterexample `wd` are commentary, not part of the claim. The case n = 0 is excluded because `hnorm` forces n ≥ 1, so the bound p ≤ n makes sense.
- **FROM_WILD: why NO.** Clause 3 is needed, and `wd` shows that. But the hypothesis is only used to get an immediate corollary:
  - Clause 3 says ψ(t) is always one of n rays. With deterministic evolution, pigeonhole plus unitary invertibility give a period of at most n. This is the textbook fact that a deterministic system with finitely many states is periodic. It is a cycle of length ≤ n of a permutation on n states, carried over to rays.
  - The real work comes from the modelling choice of a finite-dimensional ℂ^n, not from the physics of the hypothesis. Clause 3 just says "the state is in a finite set", and the rest is generic. 't Hooft's actual hypothesis is about a huge or infinite automaton. There, n ~ exp(10^120) or ∞ makes the bound physically empty, and the book notes that orbits with infinitely many states need not be periodic.
  - The physical reading, "the universe's history is exactly periodic within dim H Planck ticks", comes from the toy model's finiteness, not from 't Hooft's claim.
- **NOVELTY: why KNOWN.** 't Hooft's own book starts from this point. The "cogwheel model" (Ch. 2) is a permutation of N ontological states, described as a universal description of any system that is periodic with a period of N steps. That is the result here, phrased in the book's language rather than as a theorem in this formulation. The period matches the spectrum E_k = 2πk/(NT). Ch. 12 says that only systems with infinitely many states can have non-periodic orbits, which is the contrapositive of this result.
- **Searches:** "'t Hooft cellular automaton cogwheel model period N finite deterministic system periodic recurrence". Sources: [arXiv:1405.1548](https://arxiv.org/pdf/1405.1548), [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1), [alphaxiv 1405.1548](https://alphaxiv.org/abs/1405.1548), [Springer Ch. 12](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12), [arXiv:2008.01721](https://arxiv.org/pdf/2008.01721), [arXiv:2610.05083](https://arxiv.org/pdf/2610.05083).
- **Verdict:** not worth keeping. It is correctly formalised, but it is pigeonhole on a finite deterministic state set, a corollary the source already states.
