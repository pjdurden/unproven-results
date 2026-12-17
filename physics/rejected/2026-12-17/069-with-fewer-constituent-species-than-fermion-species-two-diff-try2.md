# With fewer constituent species than fermion species, two different collections of quarks and leptons have identical constituent content

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [069-with-fewer-constituent-species-than-fermion-species-two-diff-try2.lean](069-with-fewer-constituent-species-than-fermion-species-two-diff-try2.lean)

## Result
Suppose the hypothesis holds in a world. Then there are two different collections of observed quarks and leptons that contain exactly the same constituents. Collection `a` has `a f` copies of fermion `f` and collection `b` has `b f` copies, with `a ≠ b`. For every basic species `x`, the two collections contain the same number of `x`.

So the transition from one collection to the other is allowed by every conservation law that counts constituent species. Conserving constituent numbers therefore cannot keep all 12 quark and lepton numbers separately conserved. Some rearrangement that violates flavor, generation, baryon number or lepton number is always allowed. In the pointlike Standard-Model picture there is no such pair.

## How it follows from the hypothesis
1. For each fermion `f`, form its constituent-count vector `countVec w f`. Its entries are integers indexed by the basic species that are actually used: `s ↦ count s (content f)`.
2. The hypothesis says fewer than 12 species are used. So the 12 vectors live in `ℤ^S` with `rank S < 12 = #Fermion`. A linearly independent family cannot have more members than the rank (`LinearIndependent.fintype_card_le_finrank`, `Module.finrank_fintype_fun_eq_card`). So the vectors are linearly dependent over ℤ.
3. This gives a nonzero integer relation `∑ g f · countVec f = 0`, with `g i ≠ 0` for some `i` (`Fintype.not_linearIndependent_iff`).
4. Split `g` into its positive part `a f = (g f)⁺` and negative part `b f = (−g f)⁺`, so that `a − b = g`. Since `g i ≠ 0`, `a i ≠ b i`.
5. For a species `x` that is used, evaluate the relation at `x` and lift to ℤ. This gives `∑ a f · count x (content f) = ∑ b f · count x (content f)`.
6. For a species `x` that is not used, `x` appears in no content, so both sums are 0.

## Why the hypothesis is needed
In `elementaryWorld` each fermion is its own basic field. Counting the species `finProdFinEquiv f` in a collection gives exactly the number of copies of `f`. So two collections with the same constituent content must be identical, and `Result` fails there.

The argument depends on the part of the preon claim that says there are fewer basic species than quark and lepton species. The dimension count in step 2 is what forces the hidden relation.

```lean
/-- Two different collections of observed quarks/leptons (occupation numbers `a`, `b`)
contain exactly the same number of every basic constituent species. -/
def Result (w : World) : Prop :=
  ∃ a b : Fermion → ℕ, a ≠ b ∧
    ∀ x : Fin w.nBasic,
      ∑ f, a f * Multiset.count x (w.content f) = ∑ f, b f * Multiset.count x (w.content f)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The first sentence of the claim matches `Result`: there are two different occupation vectors `a ≠ b` with equal counts of every basic species. The interpretation paragraph says more than `Result` does:
- **Transitions.** It says the change from one collection to the other "is allowed by every conservation law that counts constituent species." `Result` is only an equality of counts and says nothing about dynamics.
- **Violations.** It says "some rearrangement that violates flavor, generation, baryon number or lepton number is always allowed." Nothing in `Result` says such a process is kinematically or dynamically allowed. The model has no spin, color, statistics or mass constraints at all. The claim's own witness shows the gap: in `rishonWorld` the relation is just u(gen 1) = u(gen 2), which is identical content with nothing being rearranged.
- **SM contrast.** "In the pointlike Standard-Model picture there is no such pair" is true of `elementaryWorld` only. It is not a statement about the Standard Model.

Because the claim attaches physical consequences that `Result` does not contain, MATCH is NO.

**FROM_WILD.** `Result` is the pigeonhole/rank fact that 12 integer vectors in ℤ^S with S < 12 are linearly dependent, rewritten as a positive and a negative part.
- It only uses the counting clause, "fewer basic species than fermion species." That clause is a cardinality condition, not the physical content of the hypothesis.
- It never uses the actually wild part, that every fermion has at least 2 constituents and so has an inside. Any world that maps 12 fermions to fewer than 12 labels gives `Result`, whether or not anything is composite. A world where every fermion is a single field, but some share a field, satisfies `Result` and violates the hypothesis.
- So the hypothesis enters as an instantiated dimension bound, and the theorem is "fewer labels than objects ⇒ a linear relation." That is known mathematics wrapped in physics vocabulary.
- The model is also degenerate: `rishonWorld` gives all three generations identical content. Generations then cannot be distinguished by content, so the result holds trivially for that witness.

**NOVELTY.** The physics is standard preon lore. With fewer constituents, the fermions' additive quantum numbers satisfy linear relations, and only the constituent-number combinations stay conserved. In the rishon model, Harari found that B and L are not separately conserved but B−L is, as long as rishon number is conserved. Harari–Seiberg define R = ½(n_T + n_V) and T = B−L as the only global U(1)s. They give processes like uud → dd e⁺ as allowed. The integer-relation statement is this observation in generic form.

Search: "rishon model conserved quantum numbers B-L constituent number conservation generations same content flavor changing"
- https://en.wikipedia.org/wiki/Rishon_model
- https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf (Harari 1979)
- https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/nuclear_physicsb_vol204.pdf (Harari–Seiberg, NPB 204, 1982)
- https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/physics_letters_b_vol98.pdf

**Verdict:** Not worth keeping. It is a trivial rank argument that doesn't depend on compositeness, the English oversells it as physics, and the physical point has been known since Harari 1979.
