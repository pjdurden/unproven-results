# Every ternary relation on the ordinals coheres on a stationary set of inaccessibles below some inaccessible

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [073-every-ternary-relation-on-the-ordinals-coheres-on-a-stationa-try2.lean](073-every-ternary-relation-on-the-ordinals-coheres-on-a-stationa-try2.lean)

## Result
Let R be any relation R(x, y, z) on ordinals, with no definability or regularity assumption. Say that an ordinal a **coheres** with k if R(x, y, a) and R(x, y, k) agree for all x, y < a. So k's R-description, cut off at a, is exactly a's own R-description.

Then there is an inaccessible k such that the inaccessible a < k that cohere with k form a stationary set: they meet every closed unbounded subset of k.

Inaccessibility is spelled out directly. It means k > omega, every map from a smaller ordinal into k is bounded below k, and every map from the power set of a smaller ordinal into k is bounded below k. Taking R empty already produces Mahlo cardinals. For general R, no way of attaching a binary relation to each ordinal can make all ordinals locally distinguishable.

## How it follows from the hypothesis
1. To each ordinal `al > omega` attach one binary structure. It has points for the ordinals up to `al` and points for pairs of them. Loops separate the two sorts, edges give the projections and the order, and edges between pair points carry an arbitrary 4-ary relation.
2. An embedding between two such structures induces a strictly increasing map j between the ordinals that preserves the 4-ary relation. Hence `al <= be`, so the structures form a proper class.
3. The hypothesis gives j from `al` to `be` with `al < be`. Markers inside the relation make j fix 0 and omega, send the top `al` to the top `be`, and respect immediate successors. So j moves some ordinal.
4. Let k be the least moved ordinal and m = j(k) > k. Then k > omega, and any prescribed countable list of ternary relations agrees at k and at m for all arguments below k.
5. If k were not regular, prescribe a short cofinal map for every singular ordinal. The maps for k and m agree, so the map for m stays below k, a contradiction.
6. For each l, enumerate the power set of l in an ordinal length c(l). If k < c(l), then k and m index the same subset of l. If k = c(l), then m = c(l) as well. Both are impossible, so c(l) < k for all l < k, and k is inaccessible.
7. If the coherent inaccessibles below k were not stationary, prescribe for each such bad ordinal a closed unbounded set avoiding them. The set for m agrees with the set for k below k, so it is unbounded in k and contains k by closure. But k is inaccessible and coheres with m, a contradiction.

## Why the hypothesis is needed
The result gives an inaccessible ordinal, in fact a Mahlo one, among the ordinals of `Type`. ZFC does not prove that such ordinals exist, if it is consistent, and neither do Lean's universes inside the lowest one. The only source of the pair k < m is the embedding between two members of a proper class, and steps 5 to 7 all use that pair.

```lean
/-- `k` is an uncountable regular strong limit, written out directly. -/
def Inacc (k : Ordinal.{0}) : Prop :=
  Ordinal.omega0 < k ∧
  (∀ t < k, ∀ f : Ordinal.{0} → Ordinal.{0}, (∀ x < t, f x < k) →
    ∃ b < k, ∀ x < t, f x < b) ∧
  ∀ l < k, ∀ g : Set (Set.Iio l) → Ordinal.{0}, (∀ X, g X < k) →
    ∃ b < k, ∀ X, g X < b

/-- `C` is closed and unbounded in `k`. -/
def Club (C : Set Ordinal.{0}) (k : Ordinal.{0}) : Prop :=
  (∀ b < k, ∃ x ∈ C, b < x ∧ x < k) ∧
  ∀ d < k, 0 < d → (∀ b < d, ∃ x ∈ C, b < x ∧ x < d) → d ∈ C

/-- The description of `k` by `R`, cut off at `a`, is the description of `a`. -/
def Coheres (R : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop)
    (a k : Ordinal.{0}) : Prop :=
  ∀ x < a, ∀ y < a, (R x y a ↔ R x y k)

/-- For every ternary relation on ordinals there is an inaccessible `k` such that the
inaccessibles below `k` cohering with `k` meet every closed unbounded subset of `k`. -/
def Result : Prop :=
  ∀ R : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop,
    ∃ k, Inacc k ∧ ∀ C : Set Ordinal.{0}, Club C k →
      ∃ a ∈ C, a < k ∧ Inacc a ∧ Coheres R a k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Match.**
- `Inacc` is correctly spelled out: uncountable, regular and strong limit. Successors and omega are excluded.
- `Club` is the standard closed-unbounded condition in k.
- `Coheres` is exactly "R(x,y,a) iff R(x,y,k) for all x,y < a".
- `Result` is then the quantifier statement in the English, with R an arbitrary relation and "ordinals" meaning `Ordinal.{0}`. The remark that empty R gives Mahlo cardinals is correct.
- The sentence about ordinals being "locally distinguishable" is loose gloss, but the theorem covers it.

**From the wild part.**
- `Hypothesis` quantifies over all subsets of `BinStr : Type 1`, so it is the second-order form of Vopenka's principle for `Type`, roughly "the universe height is a Vopenka cardinal".
- `A ≠ B` is literal inequality, so isomorphic distinct copies satisfy it trivially. Content comes only from rigid families, and the proof uses one: structures indexed by ordinals, where any embedding between different members has a critical point.
- `Result` with R empty already gives a Mahlo cardinal in `Type`. Lean's axioms do not give this, since Type 0 can be modelled by V at the least inaccessible. The modelling therefore does not supply it.
- The embedding is applied to a class coding arbitrary R plus the cofinal-map, power-set and club markers. Regularity, strong limit and stationarity all come from the resulting pair k < m, so the use is not decorative.
- Two cautions:
  - The result uses far less than Vopenka strength, only that Ord is subtle.
  - The proof uses only preservation of relations and first-order markers.
- It is neither a restatement nor an instance of the hypothesis, so I answer YES.

**Novelty.** This is the standard theory of subtle cardinals in different words. Code R(·,·,a) as A_a ⊆ a.
- **Derivation from subtlety.** Suppose Ord is subtle, and attach to each a the code of R(·,·,a) together with one of:
  - a short cofinal map, if a is singular;
  - a power-set witness, if a is not a strong limit;
  - a club avoiding the good inaccessibles, if a is a bad inaccessible.

  A coherent pair a < b then gives the result, and this is essentially steps 5–7 of the proof.
- **Baumgartner's theorem.** It is quoted as Corollary 3.13 in "Large cardinal ideals": S ⊆ κ is subtle iff for every S-list and every club C there is α ∈ S∩C with a homogeneous H ⊆ S∩C∩α that is Π^1_n-indescribable for all n. Reflecting the stationarity of H to some b ∈ H makes H∩b stationary in b, with every member cohering with b. That is the claimed statement, and it is stronger.
- **Link to Vopenka.** arXiv 2202.00549 (Definition 2.8 and its introduction) defines "Ord is subtle" for class sequences and presents it as a natural weakening of Vopenka's principle.
- **Binary-relation form.** Friedman's FOM post 251 gives Vopenka's principle as embeddings between members of proper classes of binary relations.
- **What I did not find.** No source has this exact ternary-relation sentence derived directly from Vopenka's principle. The reflection step and the derivation from subtlety above are mine. What remains is repackaging.

Searches run:
- Vopenka and "Ord is subtle".
- Subtle cardinals with stationary coherence (Baumgartner, Jensen–Kunen).
- Subtle cardinals as a weak form of Vopenka with embeddings of binary relations.

I read only part of the two ar5iv papers. The FOM post and the Wikipedia page were seen only through search summaries.

Sources:
- [Large cardinal ideals, Corollary 3.13](https://ar5iv.labs.arxiv.org/html/2102.09591)
- [Model Theoretic Characterizations of Large Cardinals Revisited](https://ar5iv.labs.arxiv.org/html/2202.00549)
- [Friedman, FOM 251: Embedding Axioms](https://cs.nyu.edu/pipermail/fom/2005-August/009023.html)
- [Subtle cardinal (Wikipedia)](https://en.wikipedia.org/wiki/Subtle_cardinal)
