# Retracts of connected subcomplexes of 2-dimensional aspherical complexes are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [044-retracts-of-connected-subcomplexes-of-2-dimensional-aspheric-try2.lean](044-retracts-of-connected-subcomplexes-of-2-dimensional-aspheric-try2.lean)

## Result
Let C be a connected, aspherical CW complex of dimension at most 2, and let E be a connected subcomplex of C. Let Y be any topological space that is a retract of E. That means there are continuous maps s : Y → E and r : E → Y with r ∘ s = id. Then Y is aspherical: π_n(Y, y) is trivial for every n ≥ 2 and every basepoint y.

Y does not need to be a CW complex, connected, Hausdorff, or a subspace of C.

## How it follows from the hypothesis
1. (`comp_mem_genLoop`) Let f be a generalized n-loop in Y based at y, meaning a map Iⁿ → Y that sends the boundary of the cube to y. Then s ∘ f is a generalized n-loop in Z based at s(y).
2. (`retract_subsingleton`, general lemma) Let s : Y → Z and r : Z → Y satisfy r ∘ s = id. If π_N(Z, s y) is trivial, then π_N(Y, y) is trivial. The argument:
   - Take two classes [f] and [g] in π_N(Y, y).
   - Push them forward to [s ∘ f] and [s ∘ g] in π_N(Z, s y). Since that group is trivial, these classes are equal, so there is a homotopy H from s ∘ f to s ∘ g that stays fixed on the boundary.
   - Compose H with r. This gives a homotopy rel boundary from r ∘ s ∘ f to r ∘ s ∘ g.
   - Since r ∘ s = id, this is a homotopy from f to g, so [f] = [g].
3. (`main`) Apply the hypothesis to C and E. It says E is aspherical, so π_n(E, s y) is trivial for every n ≥ 2. Step 2 with Z = E then gives that π_n(Y, y) is trivial.
4. (`reverse`) Take Y = E and s = r = id. Then the Result gives back the Hypothesis, so the two are equivalent.

## Why the hypothesis is needed
For Y = E with identity maps, the Result says exactly that every connected subcomplex of a connected aspherical 2-complex is aspherical. That is Whitehead's conjecture, which is open. So the Result cannot be proved without the hypothesis unless the conjecture itself is settled. The `reverse` theorem proves this equivalence formally. The hypothesis is what makes E aspherical, and the retraction argument then carries that property over to the whole class of spaces dominated by E in this way. That class includes spaces that are not CW complexes at all.

```lean
open Topology Topology.RelCWComplex

/-- Any retract `Y` of a connected subcomplex of a connected aspherical CW complex of
dimension at most 2 is aspherical. Here `Y` is an arbitrary topological space and
`s : Y → E`, `r : E → Y` are continuous with `r ∘ s = id`. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (Y : Type) [TopologicalSpace Y] (s : C(Y, E.carrier)) (r : C(E.carrier, Y)),
      (∀ y, r (s y) = y) → IsAsphericalSpace Y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what the Lean `Result` says and nothing more. Y is any topological space, s : Y → E and r : E → Y are continuous with r ∘ s = id, and the conclusion is the same asphericity predicate (π_n trivial for n ≥ 2 at every basepoint). The extra remarks (Y need not be CW, Hausdorff, etc.) are accurate. Two minor points: in Lean, C is a CW complex sitting inside a Hausdorff ambient X, which is the standard Mathlib setup. Also, the English "connected" for C and E means `IsConnected`, not path-connected. Neither changes anything. Note that the Lean `IsAsphericalSpace` does not require connectedness, so the Result does not claim Y is connected, and the English doesn't either.
- **FROM_WILD: NO.** The Result is the hypothesis plus a standard fact: π_n(Y, y) is a retract of π_n(E, s y), so a retract of a space with trivial π_n also has trivial π_n. That's basic functoriality, and steps 1–2 are exactly this textbook lemma. The submission's own `reverse` theorem shows the Result is equivalent to the hypothesis (take Y = E, s = r = id). So it's a light repackaging of Whitehead's conjecture, not a consequence that uses it in any substantive way. Extending to non-CW retracts is a cosmetic generalisation. The hypothesis is applied once and contributes only "E is aspherical".
- **NOVELTY: KNOWN.** "A retract of an aspherical space is aspherical" (more generally, π_n of a retract is a retract of π_n) is standard algebraic topology, e.g. the functoriality of homotopy groups in Hatcher. Searching for "retract of aspherical space is aspherical" found the same retract-of-π_n argument used routinely in the literature. One example is the Bestvina–Brady cohomology paper, which argues that a retract with nonzero π_n forces nonzero π_n in the larger space. Combining this with the conjecture as stated on Wikipedia gives nothing new.
- **Verdict:** not worth keeping. It restates the hypothesis and adds a trivial retract lemma.

Sources:
- [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Aspherical space (Wikipedia)](https://en.wikipedia.org/wiki/Aspherical_space)
- [The cohomology of Bestvina–Brady groups (arXiv:0711.5018)](https://arxiv.org/pdf/0711.5018)
- [Aspherical manifolds, relative hyperbolicity, simplicial volume and assembly maps (arXiv:math/0509504)](https://arxiv.org/pdf/math/0509504)
