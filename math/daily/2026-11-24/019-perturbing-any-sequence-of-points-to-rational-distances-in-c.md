# Perturbing any sequence of points to rational distances in complete algebraic general position

- Hypothesis: #19 A dense rational-distance set exists ([file](../../hypotheses/019-a-dense-rational-distance-set-exists.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed
There is a set S ⊂ R², dense in the Euclidean topology, such that |p − q| is rational for all p, q in S.

Notation: P_d is the space of real polynomials in x, y of total degree at most d, and N_d = dim P_d = (d+1)(d+2)/2. A rational set is a set with all pairwise distances rational.

## Result
**Theorem.** Assume the hypothesis. Let p_1, p_2, ... be any sequence in R² (repetitions allowed) and let ε_1, ε_2, ... be any positive reals. Then there are distinct points q_1, q_2, ... with |q_n − p_n| < ε_n for all n, such that all of the following hold:

1. Every distance |q_i − q_j| is rational.
2. The distances |q_i − q_j|, i < j, are pairwise different.
3. For every d ≥ 1 and every set B of at most N_d of the points, the evaluations f ↦ f(q), q in B, are linearly independent on P_d. Equivalently, every real-valued function on B is interpolated by a polynomial of degree at most d. In particular, no N_d of the points lie on the zero set of a nonzero polynomial of degree at most d: no 3 on a line, no 6 on a conic, no 10 on a cubic, and so on for all d simultaneously.
4. No 4 of the points lie on a circle.

**Corollary.** Let a finite straight-line plane drawing of a graph G on at least 2 vertices be given, and let ε > 0. Moving each vertex by less than ε, one obtains a plane straight-line drawing of G in which all vertex-to-vertex distances, adjacent or not, are rational and pairwise different, and in which 3 and 4 hold. After one integer dilation, all these distances are distinct positive integers.

## Why it matters
The hypothesis concerns a single set and does not itself forbid special position. The theorem shows that it yields a flexible tool: infinitely many points can be prescribed in advance, each with its own tolerance, and all algebraic coincidences in every degree can be removed at once. The theorem is equivalent to the hypothesis, since a sequence (p_n) enumerating Q² with ε_n = 1/n gives a dense set (q_n). The corollary contains a strong form of Harborth's conjecture on integral drawings of planar graphs, with non-edges also integral and all lengths distinct.

## Logic
1. **S is finite on each line and circle.** If S had infinitely many points on a line, then by theorem (B) below all but at most 4 points of S would lie on that line. If S had infinitely many points on a circle, all but at most 3 would lie on that circle. Either way, S would be contained in a closed set with empty interior, contradicting density.

2. **S is finite on each algebraic curve.** Let f be a nonzero real polynomial, and factor it into irreducibles over R. It suffices to show that S meets the zero set Z(g) of each nonconstant irreducible factor g in finitely many points. If Z(g) is finite, this is clear. Otherwise g is irreducible over C: if not, g = c·h·h̄ with c real and with h, h̄ non-proportional conjugates, so the real zeros of g are common zeros of h and h̄, which are finite in number by Bézout. So Z(g) is an infinite real curve with g absolutely irreducible. If it is a line or a circle, use step 1. Otherwise it has no line or circle component, and theorem (A) gives finiteness.

3. **Few points are automatically independent.** If |B| ≤ d+1, the evaluations at B are independent on P_d. For each b in B, choose for each other b' in B a line through b' missing b. The product of these lines has degree at most d, vanishes on B \ {b}, and is nonzero at b.

4. **Inductive choice.** Suppose distinct q_1, ..., q_n in S (n ≥ 0) satisfy 2, 3, 4 and the tolerances. Choose q_{n+1} in S inside the open disc D of radius ε_{n+1} about p_{n+1}, avoiding the following sets:
 - (a) the points q_1, ..., q_n;
 - (b) each circle centered at some q_i with radius |q_a − q_b|, a ≠ b;
 - (c) the perpendicular bisector of each pair q_i, q_j, i ≠ j;
 - (d) the circle through each three of the q_i (they are not collinear, by 3 with d = 1);
 - (e) for each d with 1 ≤ d < n and each A ⊂ {q_1, ..., q_n} with |A| < N_d, the zero set of one chosen nonzero f_{A,d} in P_d vanishing on A. Such f_{A,d} exists because |A| < dim P_d.

 These are finitely many sets, each a finite set or the zero set of a nonzero polynomial. By step 2 they contain only finitely many points of S in total. The disc D contains infinitely many points of S by density, so a choice exists.

5. **Conditions 2 and 4 persist.** A coincidence between a new distance and an old one is excluded by (b). A coincidence between two new distances is excluded by (c). A new concyclic quadruple is excluded by (d).

6. **Condition 3 persists.** Let B contain q_{n+1}, with |B| ≤ N_d, and put A = B \ {q_{n+1}}. If d ≥ n, then |B| ≤ n+1 ≤ d+1, and step 3 applies. If d < n, then |A| < N_d, so by (e) f_{A,d} vanishes on A but not at q_{n+1}. In a linear relation among the evaluations at B, applying it to f_{A,d} shows that the coefficient at q_{n+1} is 0. The remaining relation is among evaluations at A, which are independent by induction. So the relation is trivial. When |B| = N_d, these evaluations form a basis of the dual of P_d, so no nonzero f in P_d vanishes on B. This gives the last assertion of 3.

7. **Conclusion of the theorem.** The induction starts with no points and produces the whole sequence. All q_i lie in S, so 1 holds. Each of 2, 3, 4 involves only finitely many points at a time, so it holds for the full sequence.

8. **Corollary.** In a finite plane straight-line drawing, vertices are distinct, disjoint edges are disjoint segments, edges sharing a vertex meet only there, and no vertex lies on a nonincident edge. These properties survive all sufficiently small vertex perturbations:
 - Disjoint compact segments, and a vertex off a segment, have positive distance.
 - Two edges at a common vertex leave it at a nonzero angle, which varies continuously, so they still meet only at that vertex.

 Choose δ ≤ ε small enough for this, let the vertices be p_1, ..., p_m, take ε_i = δ for i ≤ m, and extend the sequence arbitrarily. Use q_1, ..., q_m from the theorem. Finally, dilate by a common denominator of the finitely many distances. Conditions 3 and 4 are invariant under dilation. ∎

## Where the hypothesis is used
Density and rationality of S are both used in step 1 (with rationality again in step 2) to show that S meets every algebraic curve in finitely many points. Density is used in step 4 to find infinitely many candidates in every disc. Rationality gives conclusion 1. Without the hypothesis the theorem is not known, since it implies the hypothesis.

## Extra inputs
- (A) Solymosi and de Zeeuw, "On a question of Erdős and Ulam" (standard): a rational set in the plane has only finitely many points in common with a real algebraic curve, unless the curve has a line or circle as a component. Hypotheses checked in step 2.
- (B) Solymosi and de Zeeuw, same paper (standard): if a rational set has infinitely many points on a line, all but at most 4 of its points are on that line; if it has infinitely many on a circle, all but at most 3 are on that circle. Hypotheses checked in step 1.
- Bézout's theorem (standard): two plane curves over C without common component meet in finitely many points.
- No unproved assumption other than the hypothesis.

## Weakest step
Step 2 carries the most weight, since it relies on the cited theorems of Solymosi and de Zeeuw (whose proof uses Faltings' theorem). Only finiteness on each single curve is needed, with no uniform bound. The one delicate elementary point is that condition 3 covers infinitely many degrees; step 3 resolves this by leaving only the finitely many degrees d < n to handle at each stage. I have not seen this formulation stated, but I have not done a literature search, and the one-degree or Harborth-type parts may be known as folklore.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND

NOTES:

**Summary.** I found no error or gap. The exact combined theorem did not turn up, but its two main ingredients are in the literature. The novelty is therefore thin, and the proof is a routine greedy extension of a known corollary.

**Cited theorems**
- (A) is Theorem 2.1 of Solymosi–de Zeeuw: "Every rational set of the plane has only finitely many points in common with an algebraic curve defined over ℝ, unless the curve has a component which is a line or a circle."
- (B) is Theorem 2.2 of the same paper: "If a rational set S has infinitely many points on a line or on a circle, then all but 4 resp. 3 points of S are on the line or on the circle."
- I checked both statements through an automated extraction of the ar5iv text, and they match the submission's use. I did not re-prove them.

**Step by step**
1. Correct. A line or circle together with at most 4 points is closed with empty interior, so it cannot contain a dense set.
2. Correct.
   - Suppose g is irreducible over R but reducible over C. Then g = c·h·h̄ with h irreducible. The factors h and h̄ are non-proportional, since otherwise a multiple of h is real and divides g. At a real point h̄(p) is the conjugate of h(p), so real zeros are common zeros, and Bézout gives finiteness.
   - If g is absolutely irreducible with Z(g) infinite, then Z(g) containing a real line or circle forces g to be proportional to that line or circle equation. So the case split is exhaustive and (A) applies.
   - Degenerate cases (a single point, or an empty "circle") fall under finite Z(g).
3. Correct. There are |B|−1 ≤ d lines. For |B| = 1 the empty product 1 works, and for B empty there is nothing to prove.
4. Correct.
   - The radii in (b) are positive, and the triples in (d) are noncollinear by condition 3 at d = 1, where N_1 = 3.
   - f_{A,d} exists by dimension count. A = ∅ is harmless, whatever nonzero f is chosen.
   - There are finitely many exclusion sets, each meeting S in finitely many points. A dense set has infinitely many points in every disc, so a choice exists.
   - The base case n = 0 is fine.
5. Correct. New–old and new–new distance coincidences are covered by (b) and (c). A new concyclic quadruple contains three old points, so (d) covers it.
6. Correct.
   - For d ≥ n, |B| ≤ n+1 ≤ d+1 and step 3 applies.
   - For d < n, |A| ≤ N_d − 1, so (e) kills the coefficient at q_{n+1}, and induction handles the rest.
   - Sets B not containing q_{n+1} are covered by induction. The "in particular" clause follows from the basis argument.
7. Correct. Each condition concerns finite subsets only.
8. Correct.
   - Non-adjacent edges and vertex–edge pairs keep positive distance.
   - Adjacent edges leave at a nonzero angle, which is stable and rules out overlap.
   - Dilation preserves P_d, circles and distinctness. The ε-closeness refers to the drawing before dilation, as stated.
   - The Harborth remark uses Fáry's theorem implicitly. It is standard, and it is not needed for the corollary.

**Use of the hypothesis.** It is used as stated and not strengthened. The claimed equivalence is right. Every disc contains a smaller concentric disc with infinitely many rationals p_n, and those with 1/n small enough give q_n in the original disc.

**Triviality.** The theorem is logically equivalent to the hypothesis, as the author admits, but it is not a verbatim restatement. All the depth is in Solymosi–de Zeeuw, and what remains is a short greedy argument.

**Novelty**
- *Condition 3 is essentially known.* For an infinite set it is the same as "curve-general position" in Solymosi–de Zeeuw: no degree-d curve contains more than d(d+3)/2 = N_d − 1 points. (If every N_d-subset is independent on P_d, so is every smaller subset.) Their Corollary 2.3 extracts an infinite curve-general subset from any infinite rational set in general position, by the same greedy construction. The submission adds prescribed locations and tolerances (possible because S is dense), distinct distances, and removal of the general-position assumption.
- *The Harborth implication is known.* Wikipedia's Erdős–Ulam article gives the same perturb-then-scale argument. Placing the vertices in a rational set makes non-edges rational automatically. The submission adds distinct lengths and conditions 3 and 4.
- *Related idea.* Tao's post chooses points of a dense rational set so as to avoid a prescribed hypersurface.
- *Recent related work.* Qiu (2026) builds infinite rational distance sets in affine general position. Its abstract page shows no density or perturbation result.
- *Conclusion.* I found no source stating the full theorem (arbitrary sequence, individual tolerances, all degrees, distinct distances). The author's hedge about folklore understates the overlap with Corollary 2.3, which is in the very paper the submission cites and should be credited.

**What I searched.** Four web searches covered Solymosi–de Zeeuw's theorems, Erdős–Ulam and Harborth perturbation, dense rational sets in general position, and "curve-general position" with approximation of sequences. I also fetched the pages below. The direct arXiv PDF was unreadable, so I used ar5iv. I read only about the first 100,000 characters of Tao's page, so later comments there were not checked.

**Closest prior work**
- [Solymosi–de Zeeuw, On a question of Erdős and Ulam (Thms 2.1, 2.2, Cor. 2.3)](https://ar5iv.labs.arxiv.org/html/0806.3095)
- [Wikipedia, Erdős–Ulam problem (Harborth implication)](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Ulam_problem)
- [Wikipedia, Harborth's conjecture](https://en.wikipedia.org/wiki/Harborth%27s_conjecture)
- [Tao's blog post on Erdős–Ulam](https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/)
- [Qiu, arXiv:2608.23529](https://arxiv.org/abs/2608.23529)

Seen in search results only:
- [The Erdős–Ulam problem, Lang's conjecture, and uniformity](https://arxiv.org/pdf/1901.02616)
- [Solymosi, Integral and rational graphs in the plane](https://arxiv.org/pdf/2402.08215)

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Independent derivation.** Let S be the dense rational set. If S meets every real algebraic curve in finitely many points, a greedy choice in each disc avoids finitely many curves per step. The apparent obstacle is that condition 3 covers infinitely many degrees. For d ≥ n, at most n+1 points always impose independent conditions on P_d, so only d < n needs attention. This is the same route as the submitted proof, and it works.

**Cited theorems.** I read the Solymosi–de Zeeuw paper through a tool summary of the ar5iv page, not line by line.
- (A) is Theorem 2.1: a rational set has finitely many points in common with a real algebraic curve unless the curve has a line or circle component.
- (B) is Theorem 2.2: infinitely many points on a line (resp. circle) forces all but 4 (resp. 3) points of the set onto it.
- "At most 4/3" in the submission is the correct reading, and the proof only needs finiteness.

**Step 1: OK.** A line or circle plus finitely many points is closed with empty interior, so it cannot contain a dense set.

**Step 2: OK.**
- If g is irreducible over R but reducible over C, then g = c·h·h̄ with h, h̄ irreducible and non-proportional. Real zeros of g are common zeros of both, hence finite by Bézout.
- Otherwise g is absolutely irreducible, so its only component is itself.
- If Z(g) is an infinite line or circle, step 1 applies. If not, (A) applies. Empty or finite zero sets are trivial, and so are constant f.

**Step 3: OK.** At most d lines are used, each missing b. B empty or a singleton is fine.

**Step 4: OK.**
- n = 0, 1, 2: the families are empty or finite. Families (b) and (c) need n ≥ 2 and (d) needs n ≥ 3.
- (d): three existing points are non-collinear by condition 3 with d = 1 (N_1 = 3).
- (e): there are finitely many pairs (d, A) with d < n, and f_{A,d} exists because |A| < dim P_d. A empty is harmless, since a nonzero polynomial still has finite intersection with S.
- Each forbidden set meets S finitely, while D ∩ S is infinite.

**Step 5: OK.** New-versus-old distance coincidences are excluded by (b), new-versus-new by (c), and concyclic quadruples by (d).

**Step 6: OK.**
- The cases d ≥ n and 1 ≤ d < n are exhaustive, and |A| ≤ N_d − 1.
- The relation applied to f_{A,d} kills the coefficient at q_{n+1}. Induction then handles A.
- Sets B not containing q_{n+1} are covered by induction.
- When |B| = N_d, independence gives a basis of the dual space, which gives the "no N_d points" claim.

**Step 7: OK.** Conditions 2–4 are finitary. The countable choices are unproblematic because S may be replaced by a countable dense subset.

**Equivalence remark: OK.** With p_n enumerating Q² and ε_n = 1/n, every open disc contains infinitely many p_n, and hence some q_n.

**Step 8: OK.**
- For a simple graph there are finitely many stability conditions: distinct vertices, disjoint edges, vertices off non-incident edges, and nonzero angle at shared endpoints (an angle of π causes no problem). All are open conditions.
- A common denominator clears finitely many rationals, and dilation preserves conditions 3 and 4 and distinctness.
- The Harborth claim follows with Fáry's theorem. The submission does not name it, but it is standard and not needed for the corollary as stated.

**Counterexample search.** I checked repeated p_n, all p_n equal, collinear or concyclic p_n, arbitrarily fast-decaying ε_n, small n, and |B| < N_d. None gives a failure.

**Hypothesis.** It is used exactly as stated (density plus rationality) and is not strengthened. Deriving finiteness on curves is legitimate via the unconditional (A) and (B).

**Novelty.** I searched for Erdős–Ulam implying Harborth, general position of dense rational sets, sequence or perturbation formulations, and degree-d curve general position. I did not find the full statement. Close prior work makes it a modest extension:
- Solymosi–de Zeeuw Corollary 2.3: an infinite rational set in general position has an infinite subset in "curve-general position", meaning no degree-d curve contains more than d(d+3)/2 = N_d − 1 of its points. This is essentially the last assertion of condition 3, for all d at once.
- Wikipedia states that a dense rational set would settle Harborth's conjecture by acting as a universal point set.
- I did not find prescribed points with individual tolerances combined with distinct distances, full interpolation independence and no 4 concyclic.
- Search limits: the PDFs of arXiv 2608.23529 and 2402.08215 could not be read through my tools, and the Wikipedia Erdős–Ulam page failed to load directly. For all of these I had search excerpts at most.

Sources:
- [Solymosi–de Zeeuw, ar5iv](https://ar5iv.labs.arxiv.org/html/0806.3095)
- [Solymosi–de Zeeuw, arXiv abstract](https://arxiv.org/abs/0806.3095)
- [Harborth's conjecture, Wikipedia](https://en.wikipedia.org/wiki/Harborth%27s_conjecture)
- [Erdős–Ulam problem, Wikipedia (search excerpt only)](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Ulam_problem)
- [Ascher–Braune–Turchet (search excerpt only)](https://arxiv.org/pdf/1901.02616)
- [Shaffaf (search excerpt only)](https://arxiv.org/pdf/1501.00159)
- [Tao's blog post (search excerpt only)](https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/)
- [Solymosi, Integral and rational graphs (PDF unreadable)](https://arxiv.org/pdf/2402.08215)
- [Qiu, Infinite rational distance sets in affine general position (PDF unreadable)](https://arxiv.org/pdf/2608.23529)
