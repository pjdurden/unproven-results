# From a dense rational-distance set to rational-distance sets dense in arbitrarily large discs and of arbitrarily small p-adic diameter

- Hypothesis: #19 A dense rational-distance set exists ([file](../../hypotheses/019-a-dense-rational-distance-set-exists.md), [Lean](../../formal/H019.lean))
- Date: 2026-11-25
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [019-from-a-dense-rational-distance-set-to-rational-distance-sets.lean](019-from-a-dense-rational-distance-set-to-rational-distance-sets.lean)
- Paper (preprint): [019-from-a-dense-rational-distance-set-to-rational-distance-sets.pdf](019-from-a-dense-rational-distance-set-to-rational-distance-sets.pdf) ([LaTeX source](019-from-a-dense-rational-distance-set-to-rational-distance-sets.tex)), DOI [10.5281/zenodo.25553387](https://doi.org/10.5281/zenodo.25553387)

## Result

For every prime p, every real R and every rational ε > 0, there is a set S of points of the plane such that:

- S is dense in the disc of radius R about the origin (the disc lies in the closure of S), and
- all distances between points of S are rational with p-adic absolute value less than ε.

So the set is real-dense on a disc as large as we like. At the same time all its distances have denominators prime to p and numerators divisible by any prescribed power of p (take ε ≤ 1 small).

The hypothesis says nothing about denominators. A dense rational-distance set may have distances with unbounded powers of p in their denominators, and no rescaling clears these.


## How it follows from the hypothesis

1. Pick three points o, a, b of the dense set S that are not collinear (`near`, `triple`). The Gram determinant of a-o and b-o is then a nonzero rational.
2. A Gram identity (`alg`, `solveD`) writes |z-w|² as a bilinear expression with fixed rational coefficients. Its arguments are the vectors (1, |z-o|², |z-a|², |z-b|²) and (1, |w-o|², |w-a|², |w-b|²).
3. Let m(z) be the largest p-adic absolute value among the four heights 1, |z-o|, |z-a|, |z-b|. Step 2 gives a constant K with |dist(z,w)|_p² ≤ K (m(z)m(w))² for all z, w in S (`bnd`, `core`).
4. Colour each z in S by which of the four heights attains m(z). There are four colours, so some colour class has closure with nonempty interior.
5. If the colour is a centre c in {o, a, b}, invert the class at c. Inversion divides dist(z,w) by |z-c||w-c|, whose p-adic size is exactly m(z)m(w). If the colour is the constant 1, do nothing. Either way all new distances are rational with p-adic size at most K+1, and the image is still dense in some disc (`invStep`).
6. Translate and scale by pⁿ. This enlarges the disc in the real metric and shrinks every distance p-adically. A large n gives radius R and p-adic size below ε.

## Why the hypothesis is needed

The conclusion contains a rational-distance set dense in a disc, which nobody knows how to construct, and the argument starts from the dense set itself. The result is also not a translation of the hypothesis. The p-adic control is absent from the hypothesis, and it is obtained only by passing to a colour class and inverting it at a suitable centre.

```lean
/-- For every prime `p`, radius `R` and `ε > 0` there is a plane set, dense in the disc of
radius `R`, all of whose distances are rational numbers of `p`-adic absolute value
less than `ε`. -/
def Result : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : ℝ) (ε : ℚ), 0 < ε →
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Metric.ball 0 R ⊆ closure S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q : ℝ) ∧ padicNorm p q < ε
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match.**
- The quantifiers agree: every prime p, every real R and every rational ε > 0, with S depending on all three.
- "The disc lies in the closure of S" is exactly `Metric.ball 0 R ⊆ closure S`. S is not required to lie inside the disc, and the English does not claim it does.
- R ≤ 0 is vacuous. x = y gives q = 0, which is harmless.
- The gloss "denominators prime to p and numerators divisible by any prescribed power of p" follows for small ε.
- "p-adic diameter" in the title means a bound on all distances below ε, which is what Lean says.
- The result is about p-adic size at one prime at a time. It gives neither global integrality nor one S for all p, and the English does not claim either. The English does not say the set is dense in the whole plane.

**From wild.**
- Result yields a rational-distance set dense in a disc. I know of no unconditional construction, and such a set is still incompatible with the Bombieri-Lang conditional theorem. So it does not follow from known mathematics.
- There is no modelling escape. The distance is the genuine Euclidean one, and q is the actual rational distance, so padicNorm is not junk.
- The hypothesis is not merely instantiated. Restricting S to a disc and scaling by pⁿ does not give a bound, because the p-adic sizes on S may be unbounded. Splitting S by size gives countably many classes, and a Baire argument fails for a countable dense S.
- The steps that close this are the Gram bound |d(z,w)|² ≤ K(m(z)m(w))², a finite colouring by the dominant height, and inversion at the matching centre.
- Reservations: the real density comes straight from S through one inversion and a similarity, so the new content is the uniform p-adic bound. The last step (arbitrary R and ε) is only scaling, so the substance is "p-adically bounded and dense in some disc". The proof is short, and as a consequence of a probably false hypothesis its value is modest. It is still neither a restatement nor a special case.

**Novelty.** I ran three searches:
1. Erdős–Ulam with p-adic bounded distances, denominators prime to p, and inversion.
2. Dense rational distance sets with p-adic valuation, dense in a disc (extended search).
3. p-integral distances together with the main authors on the problem.

None returned this statement or a p-adic strengthening of a dense rational-distance set. Absence is not proof: the method is elementary and could be folklore.

The closest items found were these. I relied on search summaries for all but the last, and did not read the papers in full:
- https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Ulam_problem notes that a single rescaling need not clear infinitely many denominators. It has conditional negative results only.
- https://arxiv.org/pdf/1501.00159 is a negative solution assuming Bombieri-Lang.
- https://arxiv.org/pdf/1901.02616 covers Lang's conjecture and uniformity.
- https://arxiv.org/pdf/0806.3095 (Solymosi and de Zeeuw) covers rational sets on curves.
- https://arxiv.org/pdf/2403.02030 covers rational and integral distances from fixed points.
- https://arxiv.org/pdf/2011.05415 covers p-adic denseness of quotient sets, which are not distance sets.
- https://arxiv.org/abs/2608.23529 covers infinite rational distance sets in affine general position. I could read only the abstract, as the PDF text was not extractable. The abstract has no density or p-adic claim.

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
Both are `def … : Prop`. The code **asserts neither of them**: it contains no theorem, no proof, and no implication `Hypothesis → Result`.

## `Hypothesis`

**Exact meaning.** There exists a set S of points in ℝ² such that:

1. S is topologically dense in all of ℝ², so every point of the plane is a limit of points of S.
2. For every ordered pair x, y ∈ S, including x = y, there is a rational q whose real cast equals the Euclidean distance from x to y.

**Details and edge cases**
- **Metric:** `EuclideanSpace ℝ (Fin 2)` has the true L² distance. The sup metric would apply to bare `Fin 2 → ℝ`.
- **x = y:** the distance is 0, so q = 0 works.
- **Choice of q:** it depends on (x, y), is unique because ℚ → ℝ is injective, and is automatically ≥ 0.
- **Empty S:** impossible, since the plane is nonempty and S is dense. S must be infinite. It must also be countable, because two fixed points plus rational distances to them leave at most two candidates per pair of distances.
- **Coordinates:** they need not be rational, and S need not have any structure.
- **Junk values:** none arise.

This is the affirmative form of the Erdős–Ulam problem. "There is" in the docstring is the content of the proposition, not a known fact.

## `Result`

**Exact meaning.** For every natural number p that is prime, every real R (any sign), and every rational ε > 0, there exists S ⊆ ℝ² such that:

1. Every point at distance strictly less than R from the origin lies in the closure of S.
2. For every ordered pair x, y ∈ S, including x = y, there is a **single** rational q with dist(x, y) = q **and** |q|_p < ε.

**Quantifier order.** S may depend on p, R and ε together. Nothing requires:
- one S for all R, so the statement does not directly assert a set dense in the whole plane;
- one S for all ε;
- one S for several primes;
- any nesting or compatibility between the sets.

**Degenerate cases and conventions**
- **R ≤ 0:** the open ball is empty, so condition 1 is vacuous and S = ∅ works. At R = 0 the origin need not be in the closure. All content is in R > 0, where S must be infinite and countable.
- **R > 0:** the ball is open, but `closure S` is closed, so the closed disc of radius R is covered too.
- **S need not lie in the disc.** It may have points outside it, and condition 2 covers those too. This costs nothing, since S ∩ ball also works (an open set keeps density).
- **x = y:** q = 0, and `padicNorm p 0 = 0 < ε`, so the diagonal imposes nothing. This agrees with the usual |0|_p = 0.
- **`padicNorm`:** it is ℚ-valued, with |q|_p = p^(−v_p(q)) for q ≠ 0. Its junk behaviour at p = 0 or 1 is excluded by `p.Prime`.
- **ε rational rather than real:** no loss, since any positive real has a smaller positive rational below it.
- **Size of ε:** if ε ≤ 1, every distance has p-adic norm < 1, so p divides its numerator in lowest terms. If ε is in (1, p], the distances are just p-integral. If ε is larger, limited powers of p may appear in the denominators.
- **Division and subtraction:** neither appears explicitly.

## What it amounts to

**R and ε are cosmetic.** Suppose that for some prime p there is one set with rational distances of *bounded* p-adic norm, dense in *some* disc of positive radius. Translate the disc's centre to the origin and scale by p^N. This enlarges the disc by p^N and multiplies every p-adic norm by p^(−N), so a large N handles every R and ε. Thus `Result` is equivalent to:

> For every prime p, there is a set dense in some nonempty open disc whose pairwise distances are all rational and have bounded p-adic norm.

The "arbitrarily small" and "arbitrary radius" wording adds nothing beyond this. What it adds to local Erdős–Ulam is the uniform bound on powers of p in the denominators.

**It is not trivially true.** Only R ≤ 0 is free. Any single instance with R > 0 already gives a rational-distance set dense in a disc, and dropping the p-adic condition and scaling gives one dense in a disc of any radius. That is a local form of the Erdős–Ulam problem, open as far as I know, and false under the Bombieri–Lang conjecture (as is `Hypothesis`).

**Relation between the two.** Neither definition refers to the other. `Hypothesis` immediately gives condition 1 and rationality, but not the p-adic bound. `Result` does not immediately give one globally dense set, because its sets vary with R. The names suggest an intended theorem `Hypothesis → Result`, but this code does not state it.

**Docstring match.** Both docstrings are essentially faithful. For `Result`, "the disc" means the open disc centred at the origin, "radius R" includes zero and negative R (vacuously), "dense in" means "closure contains" rather than "subset of", and ε is rational.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The Lean quantifies over every prime p, real R and rational ε > 0. It gives a set S, possibly depending on all three, whose closure contains the open ball of radius R about 0. All distances in S are rational with padicNorm < ε. The English says the same.
- The English does not claim one S for all R, all ε or several primes.
- "Dense in the disc" is glossed explicitly as "the disc lies in the closure of S".
- The R ≤ 0 case is vacuous and the diagonal distance 0 is harmless.
- The remark about denominators prime to p and numerators divisible by a prescribed power of p follows for ε ≤ 1 suitably small.
- The word "arbitrarily" for R and ε is cosmetic. Scaling by pⁿ reduces everything to one set, dense in some disc, with bounded p-adic distances. The English admits this in step 6, so it is a weakness of presentation and not an overclaim.

**FROM_WILD**
- Any instance with R > 0 contains a rational-distance set dense in a disc. That set is Zariski dense, so it contradicts Bombieri-Lang via the Tao/Shaffaf theorem. Result is therefore not a consequence of known mathematics, and no unconditional construction is known.
- It is not a restatement or special case. Restricting S to a disc and scaling gives real density and rationality, but no bound on powers of p in the denominators.
- Naive pigeonholing by denominator size fails. It needs countably many classes, and a countable dense set can split into countably many nowhere dense pieces.
- The proof replaces this with a finite four-colouring by the maximal height, a Gram identity bound |d(z,w)|_p² ≤ K(m(z)m(w))², and inversion at the matching centre. Density of S is used twice: for a non-collinear triple and for a somewhere-dense colour class.
- Hostile caveat: the argument is short, and inversion is a standard tool here (Solymosi–de Zeeuw). Result could be called a p-adic compactness upgrade of the local Erdős–Ulam statement. The upgrade is still a real one.
- Hostile caveat: only one prime is controlled at a time, and the set is dense only locally.

**NOVELTY**

I ran three searches (one extended) and read only the result summaries, not the full papers:
1. Erdős–Ulam with p-adic bounded distances, inversion and denominators prime to p.
2. Rational distance set dense in the plane implying p-adically integral distances.
3. Rational distance sets dense in a disc, with inversion, p-adic absolute value, and the authors Solymosi, de Zeeuw, Shaffaf, Tao, Ascher, Braune and Turchet.

None of them surfaced a p-adic boundedness or p-integrality consequence of a dense rational-distance set. The closest material was:
- Inversion preserving rational sets, Solymosi–de Zeeuw: https://arxiv.org/pdf/0806.3095
- Bombieri-Lang implies no dense set: https://arxiv.org/pdf/1501.00159
- Lang's conjecture and uniformity: https://arxiv.org/pdf/1901.02616
- Points with rational squared distance from three fixed points: https://arxiv.org/pdf/2403.02030
- Integer distance sets: https://arxiv.org/pdf/2401.10821
- Infinite rational distance sets in affine general position: https://arxiv.org/pdf/2608.23529
- Surveys of the problem: https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Ulam_problem and https://www.openproblemgarden.org/op/dense_rational_distance_sets_in_the_plane
