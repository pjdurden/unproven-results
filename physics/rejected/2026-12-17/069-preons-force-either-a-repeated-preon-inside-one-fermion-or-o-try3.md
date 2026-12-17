# Preons force either a repeated preon inside one fermion or one preon shared by three fermions

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [069-preons-force-either-a-repeated-preon-inside-one-fermion-or-o-try3.lean](069-preons-force-either-a-repeated-preon-inside-one-fermion-or-o-try3.lean)

## Result
In any world satisfying the preon hypothesis, some basic species x does at least one of these:
- it occurs at least twice inside a single observed quark or lepton; or
- it is a constituent of at least three different observed quarks and leptons.

Suppose preons are fermions. In the first case, a bound state contains identical fermions. The Pauli principle then requires a hidden antisymmetric quantum number, just as the Δ⁺⁺ (uuu) required quark color. In the second case, one preon is shared by at least three of the twelve fermions. So a preon model cannot have both "no repeated constituents" and "only pairwise sharing".

## How it follows from the hypothesis
1. For each fermion f, the sum of `count x (content f)` over all basic species x equals `card (content f)`. Species not in the content contribute 0 (`sum_univ_count`).
2. Let `mult x = ∑_f count x (content f)` be the total number of copies of species x across the twelve fermions. Swapping the order of summation gives `∑_x mult x = ∑_f card (content f)` (`total_mult`).
3. A species that no fermion uses has `mult = 0`, so the sum can be restricted to `constituentsUsed` (`used_mult`).
4. Every fermion has at least 2 constituents, so `∑_f card ≥ 24`. At most 11 species are used. If every species had `mult ≤ 2`, the total would be at most 22, which contradicts the bound of 24. So some species has `mult x ≥ 3` (`exists_three`).
5. Take that species and suppose it never occurs twice inside one fermion. Then each `count x (content f)` is 0 or 1. So `mult x` equals the number of fermions that contain x, and that number is at least 3 (`main`).

## Why the hypothesis is needed
In `elementaryWorld`, each fermion is a single field of its own. Every count is at most 1, and every species belongs to exactly one fermion, so the Result fails (`needs`). The proof uses both clauses of the hypothesis:
- **Only the "fewer species" clause holds.** Take six species, with each fermion a single field and each field used by exactly two fermions. No species is repeated inside a fermion, and none is shared by three fermions.
- **Only the "at least two constituents" clause holds.** Take twenty-four species, with each fermion made of two distinct private fields. Again no species is repeated or shared by three fermions.

The bound 2 × 11 = 22 < 24 is the step where both clauses are used together.

```lean
/-- Total number of copies of basic species `x` across the twelve observed fermions. -/
def mult (w : World) (x : Fin w.nBasic) : ℕ := ∑ f, Multiset.count x (w.content f)

/-- Some basic species either occurs twice inside one observed fermion, or is a
constituent of at least three different observed fermions. -/
def Result (w : World) : Prop :=
  ∃ x : Fin w.nBasic,
    (∃ f : Fermion, 2 ≤ Multiset.count x (w.content f)) ∨
    3 ≤ (Finset.univ.filter (fun f : Fermion => x ∈ w.content f)).card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline and the "Result" section state the Lean `Result` correctly: some basic species either occurs at least twice inside one fermion or belongs to at least three fermions. The English then goes further than the Lean statement. It says the first case "requires a hidden antisymmetric quantum number, just as the Δ⁺⁺ required color." That is not in `Result`, since the formal model has no spin, statistics or wavefunctions. The physics is also wrong as stated. Identical fermions in a bound state need the total state to be antisymmetric. That can come from the spatial, spin or other parts of the wavefunction, so a new quantum number is not forced. The Δ⁺⁺ needed colour only because its ground state is symmetric in space and spin. The English therefore claims more than the Lean proves, and part of the extra claim is false.
- **FROM_WILD:** The proof is just the pigeonhole principle. Twelve fermions with at least two constituents each give at least 24 slots. At most 11 species fill them, and 2 × 11 = 22 < 24. So some species has at least three copies, and either one fermion holds two of them or three fermions each hold one. Both clauses of the hypothesis are used, but only as counting facts, so the result says nothing about compositeness itself. The physical content of the World structure plays no part: charge additivity, masses, radii and `pointlike_iff` are all unused. Generations are also counted as separate species even though the hypothesis's own story treats them as excitations. The rishon witness shows the bound is loose, since it uses 4 species with heavy repetition. A pigeonhole corollary of a simple cardinality restatement is decorative, not something that rests on the wild idea.
- **NOVELTY:** The physics behind it is long known. Preon models with few species must repeat constituents, and the Pauli/statistics problem for identical preons is a textbook issue. Harari and Seiberg addressed it in 1981 with antisymmetry in colour and hypercolour for TTT, and later papers propose extra quantum numbers such as "metaspin". The counting step itself is an elementary exercise.
- **Search:** one query, "rishon model TTT identical preons Pauli principle hypercolor antisymmetric". Sources:
  - [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
  - [Harari–Seiberg, Phys. Lett. B 98](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/physics_letters_b_vol98.pdf)
  - [Harari–Seiberg, Nucl. Phys. B 204](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/nuclear_physicsb_vol204.pdf)
  - [Metaspin and dirishonic dark matter, arXiv:1304.3685](https://arxiv.org/pdf/1304.3685)
- **Verdict:** Not worth keeping. It is a trivial pigeonhole result with physics read into it that the proof doesn't support.
