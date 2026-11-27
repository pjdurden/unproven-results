# A Helly theorem for square-free families: arcwise connected plane sets that pairwise meet but have no common point contain a square in the union of some three

- Hypothesis: #46 Inscribed square conjecture ([file](../../hypotheses/046-inscribed-square-conjecture.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [046-a-helly-theorem-for-square-free-families-arcwise-connected-p-try2.lean](046-a-helly-theorem-for-square-free-families-arcwise-connected-p-try2.lean)

## Result
Take finitely many arcwise connected subsets of the plane (no closedness, boundedness or smoothness assumed). Suppose every two of them meet, but no point lies in all of them. Then some three of the sets (repetitions allowed) have a union containing the four vertices of a nondegenerate square.

Equivalently, if no three members have a square in their union, then pairwise intersection already forces a common point. This is Helly's theorem with Helly number 2, as for subtrees of a tree. The connectivity is purely topological, yet the obstruction to a common point is a Euclidean square.

## How it follows from the hypothesis
1. `jordan_of_loop`, `glue`, `two_arcs`: two arcs that share only their endpoints form a Jordan curve.
2. `first_hit`, `last_hit`, `bypass`: if an arc starts and ends on a second arc but leaves it in between, the last exit and first return cut out a Jordan curve inside the union of the two arcs.
3. `inter_arc`: if A ∪ B contains no Jordan curve, then A ∩ B is arcwise connected. By step 2, an arc in B between two points of A ∩ B must lie on the arc in A.
4. `triple`: let A, B, C pairwise meet, with no Jordan curve in their union. Choose x in A ∩ B, y in B ∩ C and z in A ∩ C. Follow an arc in B from x towards y until it first hits an arc in C from y to z, then follow the latter to z. This is an arc from x to z, and its corner lies in B ∩ C. If the corner is not in A, step 2 applied with an arc in A from x to z gives a Jordan curve, a contradiction.
5. `helly`: induct on the number of sets, replacing each set by its intersection with the last one. Step 3 keeps these arcwise connected, step 4 keeps them pairwise meeting, and the union of any three stays free of Jordan curves.
6. `main`: if no three sets have a square in their union, the hypothesis says that no such union contains a Jordan curve. Step 5 then gives a common point, contradicting the assumption.

## Why the hypothesis is needed
Steps 1 to 5 only produce a Jordan curve, which can be arbitrarily rough. Passing from that curve to a square is exactly the open claim. The theorem `reverse` confirms this: cutting any Jordan curve into three consecutive arcs gives three pairwise meeting sets with no common point, so Result returns an inscribed square. Hence no proof of Result can avoid the conjecture. In the forward direction, the result covers families of arbitrary arcwise connected sets, with no curve given in advance, and locates the square in only three of them.

```lean
/-- Any two distinct points of `S` are the endpoints of an arc (a continuous injective image
of a compact interval) lying in `S`. -/
def ArcwiseConnected (S : Set ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ (f : ℝ → ℂ) (a b : ℝ), a < b ∧ ContinuousOn f (Set.Icc a b) ∧
      Set.InjOn f (Set.Icc a b) ∧ f a = x ∧ f b = y ∧ ∀ t ∈ Set.Icc a b, f t ∈ S

/-- `S` contains the four vertices of a nondegenerate square. -/
def HasSquare (S : Set ℂ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, IsSquare4 a b c d

/-- If finitely many arcwise connected plane sets pairwise meet but have no point common to
all of them, then the union of some three of them contains the vertices of a square. -/
def Result : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Set ℂ),
    (∀ i, ArcwiseConnected (A i)) →
    (∀ i j, (A i ∩ A j).Nonempty) →
    (¬ ∃ p, ∀ i, p ∈ A i) →
    ∃ i j k, HasSquare (A i ∪ A j ∪ A k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.**
- The family `Fin (n+1)` is finite and nonempty.
- `i = j` in the pairwise condition only forces each set to be nonempty. This is automatic for n ≥ 1, and for n = 0 the hypotheses are contradictory.
- Singletons count as arcwise connected, as they should.
- Repetition of i, j, k is stated in the English. No closedness or boundedness is assumed, and the square is nondegenerate.
- The Helly-number-2 reformulation is the contrapositive.
- Two remarks are commentary, not part of Result: "Hence no proof of Result can avoid the conjecture" depends on the separate theorem `reverse`, and "obstruction is a Euclidean square" is gloss.

**FROM_WILD.** This is the close call. I answer NO because of how the hypothesis is used, not because Result is unconditionally provable.
- In favour of YES: Result is not known unconditionally. Cutting an arbitrary Jordan curve into three arcs gives sets that pairwise meet with no common point, and the union of any three chosen lies in J. So Result ⇒ Hypothesis. It therefore does depend on the open case of rough curves, and the hypothesis is not logically decorative.
- Against, and decisive:
  1. Steps 1–5 prove an unconditional topological theorem: pairwise-meeting arcwise connected sets with no common point have three members whose union contains a Jordan curve. The hypothesis enters once, at the end, as "that set contains a Jordan curve, so it contains a square".
  2. No geometry of squares is used. For any property P inherited by supersets, "every Jordan curve has P" gives the same theorem with P in place of "contains a square". With "inscribed rectangle" (Vaughan) it holds unconditionally, so the square is a replaceable label.
  3. Result is equivalent to the hypothesis. Its n = 2 case on three arcs of J is already the conjecture, and the general case adds only the unconditional topology. The extra strength is in recognising a Jordan curve, not in any new consequence for rough curves. `reverse`, offered as a virtue, confirms that this is a reformulation.
- Under the stated criteria (instantiated use or restatement, and NO if unsure), this is NO. A referee who counts only logical dependence could reasonably say YES.

**NOVELTY.** I found no statement of the square version. The topological core looks close to known results:
- Dendrites: pairwise-meeting closed connected subsets have a common point, stated as Lemma 2.1 in a source returned by search; I believe this is https://arxiv.org/pdf/1609.00303, but I did not open it. The present version drops closedness and any ambient dendrite.
- H. Kramer, "A Helly-type theorem for arcwise connected sets in the plane" (1977), pp. 37–42: https://ictp.acad.ro/jnaat/journal/article/view/1977-vol6-no1-art6. **Not checked.** The page has no abstract and my guessed PDF URL returned 404. By its title it could contain or imply steps 3–5, so NOT FOUND covers the square statement only. Read this paper before claiming the topological core as new.
- Topological Helly numbers: https://arxiv.org/abs/1101.6006 (seen in search results, not opened).

Status of the conjecture: I found no accepted full proof.
- https://arxiv.org/pdf/2604.27717 appeared in the search on 2026 status; the search summary says a May 2026 arXiv paper calls the problem open, but I did not open it to confirm that it is this one.
- https://figshare.com/articles/preprint/Proof_of_the_square_inscribed_in_the_Jordan_curve_problem/30119665 claims a full proof. It is an unvetted preprint and I did not evaluate it.
- https://arxiv.org/abs/2610.21076 proves Tao's area-vanishing variant for polygonal curves in the cylinder, as far as the abstract excerpt shows, not the full conjecture.

Searches run:
- inscribed square + Helly + arcwise connected
- Helly number 2 + no simple closed curve / dendrites
- square peg equivalent formulation + union of three arcs
- 2026 status of the conjecture
- Kramer 1977 theorem statement

Other sources appearing in the searches (not opened; no Helly-type version surfaced): https://en.wikipedia.org/wiki/Inscribed_square_problem, https://www.math.u-bordeaux.fr/~bmatschke/SurveyOnSquarePeg_extension14.pdf, https://arxiv.org/pdf/1611.07441
