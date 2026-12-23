# The universe's state recurs exactly, up to a global phase, within n ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [008-the-universe-s-state-recurs-exactly-up-to-a-global-phase-wit-try2.lean](008-the-universe-s-state-recurs-exactly-up-to-a-global-phase-wit-try2.lean)

## Result

For a World with Hilbert space dimension n, there is a recurrence time L with 1 ≤ L ≤ n and a unit complex number c such that, for every tick t,

ψ(t + L) = c · ψ(t).

So the actual state of the universe is exactly periodic up to a global phase, and the period is at most the dimension of the Hilbert space. This fails in ordinary finite-dimensional quantum mechanics. There, unitary evolution is only quasi-periodic: a superposition whose energy phases are incommensurate never returns exactly. Even when the state does return exactly, the return can take longer than n ticks.

## How it follows from the hypothesis

1. Condition 3 at time 0 says the initial state is a single ontological state up to a phase: ψ(0) = c₀ b(i₀), with |c₀| = 1.
2. Orbit lemma, by induction on m: ψ(m) = d · b(σ^m i₀) for some unit d. The step case uses the evolution law ψ(m+1) = Uψ(m), linearity, and condition 1, which says U b(j) = e · b(σ j). Multiplying the phases gives the new phase d·e, and σ^(m+1) i₀ = σ(σ^m i₀).
3. Pigeonhole: the n+1 points σ^0 i₀, ..., σ^n i₀ lie in a set of n elements, so σ^a i₀ = σ^b i₀ for some a < b ≤ n. Because σ^a is injective, σ^(b-a) i₀ = i₀. Set L = b − a, so 1 ≤ L ≤ n.
4. By steps 2 and 3, ψ(L) = d · b(i₀) = (d c₀⁻¹) · ψ(0). The factor c = d c₀⁻¹ has norm 1.
5. Induction on t: ψ(t+1+L) = U ψ(t+L) = U(c ψ(t)) = c U ψ(t) = c ψ(t+1).

## Why the hypothesis is needed

The decisive ingredient is condition 3, "no real superpositions." Take n = 2, U = diag(1, i), the standard basis, σ = id, and no pointer observables. This World satisfies conditions 1 and 2, so a permuting basis alone is not enough. Now take the superposed state ψ(t) = (3/5, iᵗ · 4/5). If L = 1, the first component forces c = 1, and the second then forces i = 1. If L = 2, c = 1 again, and the second component then forces −1 = 1. Both are false, so Result fails.

```lean
/-- Exact recurrence: the actual state returns to itself, up to a global phase,
after some number of ticks `L` with `1 ≤ L ≤ n`, and it keeps doing so forever. -/
def Result (w : World) : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ L ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t : ℕ, w.ψ (t + L) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The English claim and `Result` say the same thing: there is an L with 1 ≤ L ≤ n and a unit phase c such that ψ(t+L) = c·ψ(t) for every t. The background remarks hold up:
- Finite-dimensional unitary evolution is generally only quasi-periodic.
- Exact return can take longer than n ticks. For example, n = 2 with U = diag(1, e^{2πi/5}) has period 5.
- The counterexample in "why the hypothesis is needed" is valid for L = 1 and L = 2.

Nothing in the English claims more than `Result`.

**2. From the wild part: no.** The result does use condition 3 ("no real superpositions"), but only in a trivial way:
- Conditions 1 and 3 together say the state is always a basis vector and that one step moves it to another basis vector by a permutation σ of n elements. That is just a finite, reversible, deterministic automaton written in Hilbert-space notation.
- "The orbit of a permutation of n points returns within n steps" is a standard fact you get from pigeonhole. `Result` is that fact with phases carried along. Nothing about quantum mechanics, or about the physics of 't Hooft's proposal, takes part in the argument.
- The bound L ≤ n comes entirely from the modelling choice of a finite-dimensional space. In 't Hooft's actual setting the lattice is enormous or infinite, so "recurs within n ticks" has no physical bite. Ordinary quantum mechanics in finite dimensions already gives Poincaré-style approximate recurrence. Changing approximate to exact cannot be tested, because you can't tell them apart at Planck-scale precision over recurrence times of order dim H.
- Condition 2, the pointer observables, plays no role at all. It is decorative here.

The result is a restatement of "finite deterministic automaton ⇒ periodic", which is one of 't Hooft's starting points, not a consequence of his hypothesis.

**3. Novelty: known.** 't Hooft's "cogwheel model" is exactly this: an N-state deterministic system that returns to its starting state after N steps. He discusses it, and the equally spaced energy spectrum it implies, in arXiv:1405.1548 (*The Cellular Automaton Interpretation of Quantum Mechanics*, Springer 2016, ch. 2 and ch. 12) and in "Hilbert Space in Deterministic Theories". He also notes that larger deterministic models break up into finite periodic orbits like this. Search used: "'t Hooft cellular automaton interpretation cogwheel model periodic finite automaton period N".

**Verdict:** don't keep it. It's a correct formalisation, but the content is pigeonhole on a finite permutation. It is already in the source and has no physical consequence that could be tested.

Sources:
- [arXiv:1405.1548 ('t Hooft, CA Interpretation of QM)](https://www.arxiv.org/pdf/1405.1548v1)
- [Springer book PDF](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
- [Springer ch. 12 (discrete cogwheel spectrum)](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- ['t Hooft, Hilbert space in deterministic theories (cogwheel)](https://webspace.science.uu.nl/~hooft101/gthpub/StueckelPescGtH.pdf)
- [alphaxiv summary of 1405.1548](https://alphaxiv.org/abs/1405.1548)
