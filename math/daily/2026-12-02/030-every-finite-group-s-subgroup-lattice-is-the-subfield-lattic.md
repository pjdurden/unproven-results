# Every finite group's subgroup lattice is the subfield lattice of a number field

- Hypothesis: #30 Inverse Galois problem, positive answer ([file](../../hypotheses/030-inverse-galois-problem-positive-answer.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-02
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
- Lean: [030-every-finite-group-s-subgroup-lattice-is-the-subfield-lattic.lean](030-every-finite-group-s-subgroup-lattice-is-the-subfield-lattic.lean)

## Result
For every finite group G there is a number field K (a finite-dimensional field extension of ℚ) whose subfields are in order-reversing one-to-one correspondence with the subgroups of G. More precisely, the lattice of intermediate fields of K/ℚ is order-isomorphic to the dual of the subgroup lattice of G.

So any finite subgroup lattice, however irregular, would show up exactly as the arrangement of subfields inside some single number field.

## How it follows from the hypothesis
1. Fix a finite group G. The hypothesis gives a field K with an algebra structure over ℚ. K/ℚ is finite-dimensional and Galois, and there is a group isomorphism e : G ≃* Gal(K/ℚ).
2. Because K/ℚ is finite and Galois, the fundamental theorem of Galois theory (`IsGalois.intermediateFieldEquivSubgroup`) gives an order isomorphism from the intermediate fields of K/ℚ to the dual of the subgroup lattice of Gal(K/ℚ). It sends a subfield to the subgroup fixing it.
3. The isomorphism e⁻¹ : Gal(K/ℚ) ≃* G carries subgroups to subgroups and preserves inclusion. This gives an order isomorphism Subgroup Gal(K/ℚ) ≃o Subgroup G (`MulEquiv.mapSubgroup`). Its order dual is an isomorphism of the dual lattices.
4. Composing steps 2 and 3 gives IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ. K is finite-dimensional over ℚ, so K is the required number field.

## Why the hypothesis is needed
The Result only asks for some number field, not necessarily a Galois one. Even so, the subfield lattice of any finite extension of ℚ is an interval [H, Γ] in the subgroup lattice of the Galois group Γ of its Galois closure. To get exactly the subgroup lattice of G, you need a Galois group over ℚ, together with a subgroup H of it, so that the interval [H, Γ] looks like the subgroup lattice of G turned upside down. The easy choice is a Galois extension with group G, and producing one for arbitrary G is exactly the open inverse Galois problem.

No unconditional way of getting such intervals for all finite groups is known. Known constructions such as S_n over ℚ give intervals that end at S_n, not at G. The deep input in this proof is the hypothesis. The rest is the Galois correspondence and moving subgroups along an isomorphism.

```lean
/-- Every finite group's subgroup lattice, turned upside down, is the lattice of
subfields of some number field. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ Nonempty (IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:
- **Match.** The English body says "order-reversing one-to-one correspondence" and "the dual of the subgroup lattice". That is exactly `IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ`. "Number field" means a finite-dimensional extension of ℚ, which is what `FiniteDimensional ℚ K` says. "Subfields" covers ℚ and K themselves, as Mathlib's `IntermediateField` does. One flaw in wording: the heading, "subgroup lattice is the subfield lattice", drops the order reversal. The body states it correctly, so this does not change the verdict.
- **From the wild part.** Result is weaker than the hypothesis: it only asks for some number field, not a Galois one. Its subfield lattice would be an interval [H, Γ], turned upside down, inside some realizable Galois group Γ. The trap would be an unconditional construction, such as an interval in S_n or a group with the same subgroup lattice as G that is already realized. Neither is available in general:
  - If H contains a normal subgroup N with Γ/N ≅ G, the fixed field of N realizes G outright. So any unconditional construction needs H with essentially trivial core.
  - Showing a given finite lattice is an interval [H, Γ] in some finite group is the Pálfy–Pudlák problem. It is open even without the extra condition that Γ be realizable over ℚ.
  - For a sporadic simple group such as M23, I know of no other group with the same subgroup lattice, and none that is already realized. So Result for M23 is not known unconditionally.

  So Result does depend on the wild part.
- **Hostile caveat on worth.** The derivation is just the Galois correspondence plus moving subgroups along the isomorphism. Result is essentially the inverse Galois problem read at the level of lattices, and it is barely more than a restatement of the hypothesis. It would only matter if someone proved Result without the inverse Galois problem, and that would be an open lattice-representation problem of the Pálfy–Pudlák kind. As a consequence of the hypothesis it is thin. I'd keep it only as a low-value corollary.
- **Searches.**
  - "every finite lattice subfield lattice of a number field interval subgroup lattice Pálfy–Pudlák"
  - "lattice of intermediate fields number field isomorphic dual subgroup lattice of arbitrary finite group"

  Neither found this statement as a theorem or a conjecture. Related background:
  - [Finite lattice representation problem (Wikipedia)](https://en.wikipedia.org/wiki/Finite_lattice_representation_problem)
  - [DeMeo, Congruence lattices of finite algebras, arXiv:1204.4305](https://arxiv.org/pdf/1204.4305)
  - [Aschbacher, On intervals in subgroup lattices of finite groups, JAMS 2008](https://www.ams.org/jams/2008-21-03/S0894-0347-08-00602-4/)
  - [Pálfy, Intervals in subgroup lattices of finite groups](https://www.cambridge.org/core/books/groups-93-galwayst-andrews/intervals-in-subgroup-lattices-of-finite-groups/C260E93ED26537DB1F5E7DE13CC42C93)
  - [Interval enforceable properties of finite groups, arXiv:1205.1927](https://ar5iv.arxiv.org/html/1205.1927)

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
## What the two definitions assert

Neither is a theorem. Both are `def`s of type `Prop`, so they name statements and prove nothing.

### `Hypothesis`

**Literal reading.** For every type `G` in universe `Type` (that is, `Type 0`), for every group structure on `G`, and assuming `G` is finite, there exist:
- a type `K : Type`,
- a field structure on `K`,
- a `ℚ`-algebra structure on `K`, compatible with that field structure,

such that all three of these hold:
1. `K` is finite-dimensional as a `ℚ`-vector space.
2. `K/ℚ` is Galois. In Mathlib, `IsGalois` means separable and normal. Separability is automatic in characteristic 0.
3. There is at least one multiplicative isomorphism `G ≃* (K ≃ₐ[ℚ] K)`. The group structure on `K ≃ₐ[ℚ] K` is Mathlib's `AlgEquiv.aut`, where multiplication is composition: `σ * τ = σ ∘ τ`.

**Edge cases and degenerate cases:**
- **Universe.** The restriction to `G : Type` loses nothing, because every finite group is isomorphic to one in `Type 0`.
- **Empty `G`.** This can't happen, because `[Group G]` provides `1`.
- **Trivial `G`.** Satisfied by `K = ℚ`, with dimension 1 and a trivial automorphism group.
- **Characteristic.** Any `Algebra ℚ K` on a field forces characteristic 0, so no characteristic-`p` field can sneak in. A field has at most one `ℚ`-algebra structure, so the existential over `Algebra ℚ K` gives no extra freedom.
- **`FiniteDimensional` is redundant.** `IsGalois` in Mathlib allows infinite algebraic extensions. But such an extension has an infinite automorphism group, which can't be isomorphic to a finite `G`. So condition 3 already forces finite dimension.
- **Fidelity.** This is exactly the Inverse Galois Problem over ℚ, which is open. The docstring is accurate.

### `Result`

**Literal reading.** For every finite group `G : Type`, with any group structure, there exist a type `K : Type`, a field structure on it and a `ℚ`-algebra structure, such that:
1. `K` is finite-dimensional over `ℚ`, and
2. there is at least one order isomorphism between:
   - the set of intermediate fields `ℚ ⊆ L ⊆ K`, ordered by inclusion, and
   - the order dual of the subgroups of `G` (subgroups ordered by inclusion, then reversed).

Every subfield of a characteristic-0 field contains ℚ, so the intermediate fields are exactly all the subfields of `K`. The docstring's "lattice of subfields, upside down" is therefore literally correct.

**What it does not say (taking it at face value):**
- **No Galois condition.** `K/ℚ` doesn't have to be Galois.
- **No link to automorphisms.** The order isomorphism is purely abstract. It is not required to come from any group action or from `Aut(K/ℚ)`, and nothing says `G` acts on `K` at all.
- **Only `G`'s subgroup lattice matters.** Different groups can have isomorphic subgroup lattices. For example, `ℤ/p` and `ℤ/q` both have a 2-element chain. So `Result` for `G` says nothing about `G` beyond that lattice.
- **Non-Galois example.** For `G = ℤ/3`, the field `K = ℚ(∛2)` works. It has degree 3, a prime, so it has exactly two subfields, `ℚ` and `K`, and that matches `Sub(ℤ/3)ᵒᵈ`. Yet `ℚ(∛2)/ℚ` isn't Galois, and its automorphism group is trivial, not `ℤ/3`. More generally, for `G = ℤ/p`, any extension of degree `p` works.
- **Trivial `G`.** This forces exactly one intermediate field, so `K ≅ ℚ`.
- **`FiniteDimensional` is again redundant.**
  - Infinite algebraic `K/ℚ`: it has infinitely many finite subextensions.
  - Transcendental `K/ℚ`: if `t` is transcendental, the fields `ℚ(t) ⊋ ℚ(t²) ⊋ ℚ(t⁴) ⊋ …` are all distinct.

  Either way the lattice is infinite, so it can't match the finite lattice `Sub(G)`.

### How the two relate

- **`Hypothesis → Result` holds.** Take the Galois `K` from `Hypothesis`. The fundamental theorem of Galois theory gives `IntermediateField ℚ K ≃o (Subgroup Gal(K/ℚ))ᵒᵈ`. Then transport the subgroup lattice along `G ≃* Gal(K/ℚ)`.
- **The converse doesn't follow from these statements.** `Result` is much weaker than its framing suggests: it is a lattice-realization statement for subfield lattices of number fields, not a Galois-group statement.
- **What `Result` actually needs.** A number field `K` with Galois closure group `Γ` and `H = Gal(closure/K)` has subfield lattice equal to the interval `[H, Γ]`, reversed. So `Result` asks for a group `Γ` realizable over ℚ, and a subgroup `H`, with `[H, Γ] ≅ Sub(G)`. The non-Galois example above shows this can be met without realizing `G` itself.
- **Status.** I'm not claiming whether `Result` is known unconditionally. Nothing in the code establishes it, and the code gives no evidence that it is "a result".

Referee:
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **Match.** The Lean `Result` gives an order isomorphism `IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ`, so the subfield lattice is the subgroup lattice turned upside down. The body text of the English claim says this correctly. The headline does not: it says the subgroup lattice "is the subfield lattice of a number field". That is a different statement, because Sub(G) is not self-dual in general. A hostile reading takes the headline at its word, so the answer is NO.
- **From the wild part.** The proof is just the Galois correspondence (`IsGalois.intermediateFieldEquivSubgroup`) plus moving subgroups along G ≃ Gal(K/ℚ). It keeps only the lattice shadow of the Inverse Galois Problem and throws away the Galois group, which is the actual content. That is a one-step weakening, so the hypothesis is used directly but in a near-decorative way.
- **Is the Result really harder than known math?** Not shown. The blind reader shows it is strictly weaker than the hypothesis: for G = ℤ/p, any non-Galois field of degree p works, such as ℚ(∛2) for p = 3. In general it only needs a group Γ realizable over ℚ and a subgroup H such that the reversed interval [H, Γ] has the right shape. The "why the hypothesis is needed" section only argues that no other construction is known. It does not show that the Result is as hard as the Inverse Galois Problem.
- **Partial cases are already known.** Shafarevich's theorem realizes every solvable group over ℚ, so the Result already holds for all solvable G, and also for every other group known to be realizable.
- **Search.** I found no statement of this lattice version as an open problem or as a theorem. The closest work is about intervals in subgroup lattices (Pálfy–Pudlák and related papers) and subfield lattices of finite fields.
- **Verdict.** Not worth keeping. It is a restatement of the Inverse Galois Problem through the Galois correspondence, there is no evidence that it needs the hypothesis, and the headline misstates it.

Sources:
- [On intervals in subgroup lattices of finite groups (JAMS)](https://www.ams.org/jams/2008-21-03/S0894-0347-08-00602-4/)
- [Interval enforceable properties of finite groups](https://ar5iv.arxiv.org/html/1205.1927)
- [PJM 264(1) 2013, subfield vs subgroup lattices](https://msp.org/pjm/2013/264-1/p09.xhtml)
- [Lattice of subgroups (Wikipedia)](https://en.wikipedia.org/wiki/Lattice_of_subgroups)
- [Inverse Galois problem (Wikipedia)](https://en.wikipedia.org/wiki/Inverse_Galois_problem)
