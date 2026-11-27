# Under small random noise, generic systems have long scale ranges with a constant, slowly growing number of stationary states

- Hypothesis: #100 Palis global finitude conjecture ([file](../../hypotheses/100-palis-global-finitude-conjecture.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed

Let M be a closed smooth Riemannian manifold with distance d and normalized volume m. Fix r in {1, 2, ..., ∞} and give Diff^r(M) the C^r topology.

**Formulation (H), topological basins.** The set F of all f in Diff^r(M) with the following property is dense. There are finitely many compact sets A_1, ..., A_k such that f(A_i) = A_i, each A_i contains a point whose full orbit {f^n(a) : n ∈ ℤ} is dense in A_i (transitivity), and the basins B(A_i) = {x : ω(x) ⊂ A_i} satisfy m(B(A_1) ∪ ... ∪ B(A_k)) = 1.

No physical measures, convergence of time averages, or stochastic stability are assumed. Some transitivity requirement is needed for the claim to have content, since otherwise A = M always works.

**Alternative reading (H').** Probability measures μ_1, ..., μ_k replace the A_i, and the basin of μ_i is {x : (1/n) Σ_{0≤i<n} δ_{f^i(x)} → μ_i weak*}. The result below holds under either reading, and step 3 proves both cases.

## Result

For ε > 0, a nonempty set S ⊂ M is **ε-absorbing** for f if the open ball B(f(y), ε) is contained in S for every y in S. Let T_f(ε) be the maximal number of pairwise disjoint ε-absorbing sets. Step 1 shows 1 ≤ T_f(ε) < ∞. Step 5 shows that T_f(ε) is exactly the number of ergodic stationary measures of the noisy system "apply f, then jump to a uniformly distributed point of the ε-ball".

**Theorem (assuming (H) or (H')).** Let ω : (0, ∞) → (0, ∞) be nondecreasing and unbounded (growing as slowly as desired). Let ρ : (0, ∞) → (0, ∞) satisfy ρ(ε) ≤ ε (decaying as fast as desired). Then there is a residual set G in Diff^r(M) such that each f in G has scales ε_j → 0 and integers c_j with

T_f(t) = c_j for all t in [ρ(ε_j), ε_j], and c_j ≤ ω(1/ε_j).

**Corollary.** Let 𝒩 in Diff^r(M) be a nonempty open set in which diffeomorphisms with infinitely many sinks are residual. Then for generic f in 𝒩, the theorem holds and also c_j → ∞.

## Why it matters

- The hypothesis concerns a dense set, which may be meager. In a Newhouse domain, generic systems have infinitely many sinks. The theorem still forces a trace of finitude on generic systems: the number of noisy stationary states stays exactly constant over arbitrarily long scale ranges, for example ρ(ε) = exp(−exp(1/ε)), and is arbitrarily small compared with the scale.
- In general, volume gives only T_f(ε) = O(ε^{−dim M}), and monotonicity alone allows T_f to jump at a regular rate with no long plateaus.
- It gives a refutation strategy. Suppose that, for some ω as above and some nonempty open set of diffeomorphisms, every f in that set satisfies T_f(ε) > ω(1/ε) for all sufficiently small ε (the threshold may depend on f). Then (H) and (H') are false.

## Logic

1. **Elementary facts.** M is ε-absorbing, so T_f(ε) ≥ 1. Each ε-absorbing set contains an ε-ball, and ε-balls have volume bounded below by a positive constant by compactness, so T_f(ε) is finite. If t' ≤ t, every t-absorbing set is t'-absorbing. Hence T_f is nonincreasing in t.

2. **Stability.** Suppose sup_x d(f(x), g(x)) ≤ δ < t. Then
   T_f(t + δ) ≤ T_g(t) ≤ T_f(t − δ).
   Indeed, if S is (t+δ)-absorbing for f, then for y in S we have B(g(y), t) ⊂ B(f(y), t+δ) ⊂ S, so S is t-absorbing for g. Exchanging f and g, a t-absorbing set for g is (t−δ)-absorbing for f.

3. **If f is in F, then T_f(ε) ≤ k for every ε > 0**, where k is the number of attractors (or measures). Let S_1, ..., S_p be disjoint and ε-absorbing. Put S_a' = ∪_{y∈S_a} B(f(y), ε).
   - S_a' is open, nonempty and contained in S_a. It is ε-absorbing: if y is in S_a' ⊂ S_a, then B(f(y), ε) ⊂ S_a' by definition. The S_a' are pairwise disjoint.
   - f(cl S_a') ⊂ S_a'. Given z in cl S_a', choose y in S_a' with d(f(y), f(z)) < ε. Then f(z) is in B(f(y), ε) ⊂ S_a'. Put K_a = f(cl S_a'), a compact subset of S_a'.
   - For x in S_a', f^n(x) is in K_a for all n ≥ 1, so ω(x) is a nonempty subset of K_a.
   - S_a' is open and nonempty, so it has positive volume and contains a point x_a of the basin of some index i(a).
   - *Under (H).* ω(x_a) ⊂ A_{i(a)} ∩ S_a', so A_{i(a)} meets S_a'. If i(a) = i(b) = i with a ≠ b, then S_a' and S_b' are open sets meeting A_i, so the dense orbit in A_i visits both. Both sets are forward invariant, so a sufficiently late point of that orbit lies in both, contradicting disjointness.
   - *Under (H').* All points f^n(x_a), n ≥ 1, lie in the compact set K_a, so μ_{i(a)}(K_a) = 1. If i(a) = i(b) with a ≠ b, then one probability measure gives full mass to two disjoint sets, a contradiction.

   In both cases a ↦ i(a) is injective, so p ≤ k.

4. **Baire argument.** Let U_j be the set of g for which there are ε in (0, 1/j) and an integer c ≤ ω(1/ε) with T_g = c on [ρ(ε), ε]. We show that the interior of U_j contains F.
   - Let f be in F. By steps 1 and 3, T_f is integer valued, nonincreasing and bounded by k. So there are ε_0 > 0 and c with T_f = c on (0, ε_0].
   - Choose ε < min(1/j, ε_0/2) with ω(1/ε) ≥ c, and put δ = ρ(ε)/2.
   - Let g satisfy sup_x d(f(x), g(x)) ≤ δ, which holds on a C^r neighborhood of f. For t in [ρ(ε), ε] we have 0 < t − δ and t + δ ≤ 3ε/2 < ε_0. Step 2 gives c = T_f(t+δ) ≤ T_g(t) ≤ T_f(t−δ) = c. So g is in U_j.

   By the hypothesis F is dense, so each int U_j is open and dense. Hence G = ∩_j int U_j is residual, and it is dense since Diff^r(M) is Baire. Each f in G is in every U_j, which gives ε_j < 1/j and c_j as claimed. This proves the theorem.

5. **Meaning of T_f.** Let P(x, E) = m(E ∩ B(f(x), ε)) / m(B(f(x), ε)). Claim: P has exactly T_f(ε) ergodic stationary probability measures.
   - *At least T_f(ε).* Take p = T_f(ε) disjoint absorbing sets and form S_a' as in step 3. If z is in cl S_a' and w is in B(f(z), ε), then w is in B(f(y), ε) ⊂ S_a' for y in S_a' close to z. So P(z, S_a') = 1 for all z in cl S_a'. P is Feller because metric spheres have volume zero. Krylov-Bogoliubov on the compact set cl S_a' gives a stationary measure there. By ergodic decomposition there is an ergodic stationary measure λ_a carried by cl S_a', and λ_a(S_a') = ∫ P(z, S_a') dλ_a(z) = 1. Disjointness of the S_a' makes the λ_a distinct.
   - *At most T_f(ε).* Let λ_1, ..., λ_q be distinct ergodic stationary measures. They are mutually singular. By stationarity λ_a has density h_a(w) = ∫ 1_{d(f(y),w)<ε} / m(B(f(y), ε)) dλ_a(y) ≥ λ_a{y : d(f(y), w) < ε}. Put V_a = ∪_{z ∈ supp λ_a} B(f(z), ε). If w is in B(f(z), ε) with z in supp λ_a, then {y : d(f(y), w) < ε} is an open neighborhood of z, so h_a(w) > 0. Thus h_a > 0 on the open set V_a, so V_a ⊂ supp λ_a, and V_a is ε-absorbing. If V_a ∩ V_b were nonempty for a ≠ b, both densities would be positive on a nonempty open set, contradicting mutual singularity. So the V_a are disjoint and q ≤ T_f(ε).

6. **Corollary.** Let f be in G ∩ 𝒩 with infinitely many sinks; such f are generic in 𝒩. Given p, choose p distinct sink orbits. Each has an open neighborhood V_a with f(cl V_a) ⊂ V_a, and these can be chosen pairwise disjoint. For all ε > 0 smaller than every distance from the compact set f(cl V_a) to M \ V_a, each V_a is ε-absorbing. So T_f(ε) ≥ p for all small ε. Hence T_f(ε) → ∞ as ε → 0, and c_j = T_f(ε_j) → ∞. ∎

## Where the hypothesis is used

Only in step 4, through step 3.

- Full measure of the basins together with finiteness of k gives the uniform bound T_f ≤ k at all scales for f in F. It follows that T_f is eventually constant.
- Density of F makes every int U_j dense.

Steps 1, 2 and 5 and the divergence in step 6 do not use the hypothesis.

## Extra inputs

- Baire category theorem, and Diff^r(M) is a Baire space for 1 ≤ r ≤ ∞, being open in the completely metrizable space C^r(M, M) (standard).
- Riemannian volume: ε-balls have volume bounded below on a compact manifold, and metric spheres have volume zero (standard).
- Only for step 5: the Krylov-Bogoliubov theorem for Feller kernels on compact metric spaces, ergodic decomposition of stationary measures, and mutual singularity of distinct ergodic stationary measures (standard).
- Only for step 6: a sink orbit has arbitrarily small open neighborhoods V with f(cl V) ⊂ V (standard).
- Only to show that the corollary is not vacuous: Newhouse's theorem on infinitely many sinks, for surface diffeomorphisms of class C^r, 2 ≤ r < ∞, near a dissipative saddle with a homoclinic tangency (standard). The corollary itself takes 𝒩 as given.

No other assumptions are made.

## Weakest step

The formulation of "attractor", which the one-line claim does not define. Step 3 needs attractors to be indecomposable, here in the weak form of a dense two-sided orbit. It does not need the basins to be statistical, and it also works if they are (reading (H')). Mathematically, the point needing most care is step 4: the closeness δ = ρ(ε)/2 is chosen after ε, so ρ may decay arbitrarily fast. The theorem concerns only a sequence of scales depending on f and gives no bound on how sparse that sequence is.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND

NOTES:

**Hypothesis.**
- (H) is not a strengthening of Palis's conjecture. It keeps only density, finiteness, full-measure basins and transitivity, and drops physical measures and stochastic stability. (H') is the statistical reading.
- Step 3 uses less than full measure. It needs only that the union of the basins meets every nonempty open set.

**Step 1.** Correct. M is absorbing, each absorbing set contains an ε-ball, and ball volumes are bounded below. Monotonicity runs in the stated direction.

**Step 2.** Correct. Both inclusions follow from the triangle inequality, and δ < t keeps t − δ positive.

**Step 3.** Correct.
- S_a' is open, absorbing and contained in S_a, and f(cl S_a') ⊂ S_a' holds by uniform closeness.
- ω(x_a) is nonempty and lies in K_a ⊂ S_a'.
- (H): the two-sided dense orbit visits both open sets. Forward invariance then puts a late iterate in both, which is a contradiction. The two-sided orbit causes no problem.
- (H'): f^n(x_a) ∈ K_a for n ≥ 1, so portmanteau for closed sets gives μ(K_a) = 1. Disjointness of the K_a gives injectivity.

**Step 4.** Correct.
- T_f is nonincreasing in t and bounded by k, so it is constant on some (0, ε_0].
- The order of choices is sound: first ε with ω(1/ε) ≥ c, then δ = ρ(ε)/2.
- For t ∈ [ρ(ε), ε], t − δ ≥ ρ(ε)/2 > 0 and t + δ ≤ 3ε/2 < ε_0. The two bounds squeeze T_g(t) to c on a C^0-ball, which contains a C^r-neighborhood.
- So int U_j contains the dense set F and is open and dense. Baire applies for 1 ≤ r ≤ ∞. F itself may be meager, which the argument allows.

**Step 5.** Correct.
- The Feller property follows from null metric spheres.
- Krylov–Bogoliubov applies because P(z, S_a') = 1 on cl S_a'. Ergodicity there passes to M because cl S_a' is absorbing.
- The density bound uses m ≤ 1, which holds since m is normalized. Positivity on V_a gives V_a ⊂ supp λ_a, so V_a is absorbing.
- Mutual singularity gives disjointness, so q ≤ T_f(ε) for any finite number q of distinct ergodic measures.

**Step 6.** Correct. Disjoint trapping neighborhoods of p sinks are ε-absorbing for small ε, so T_f(ε) ≥ p eventually. Distinctness makes M \ V_a nonempty.

**Non-blocking remarks.**
- In "Why it matters", "in a Newhouse domain, generic systems have infinitely many sinks" should say *dissipative* Newhouse domain. The "Extra inputs" section says this correctly, and the remark is not used in the proof.
- The refutation strategy is valid but nearly immediate. Step 3 applied to one f ∈ F in the open set already gives the contradiction.

**Cited theorems.** Baire, Krylov–Bogoliubov, ergodic decomposition, mutual singularity and Newhouse are all standard, and I found their hypotheses met. Newhouse is used only for non-vacuity.

**Triviality.** The argument is short, but it is not a restatement. It moves a bound from a dense, possibly meager set to a residual set on which T_f itself may be unbounded. I found no unconditional proof.

**Searches.** I ran four searches and read only their result summaries, not the full papers:
1. Palis finitude with random perturbations, vanishing noise and infinitely many sinks.
2. Araújo's theorem on random maps.
3. The number of ergodic stationary measures under bounded noise as ε → 0, with genericity and emergence.
4. Generic consequences of the finitude conjecture at a sequence of scales, and Berger's emergence.

None showed the residual long-plateau, slow-growth statement.

**Closest prior work.**
- Palis, the source of the hypothesis: https://www.numdam.org/item/AST_2000__261__335_0.pdf
- Araújo, finitely many physical measures at fixed noise (close in setting to the finiteness in steps 1 and 5): https://arxiv.org/abs/math/0607433
- Araújo, "Infinitely Many Stochastically Stable Attractors", asks what happens as the noise shrinks to zero: https://arxiv.org/abs/math/0607434
- Bifurcations of stationary measures of random diffeomorphisms, finiteness and generic stability under bounded noise: https://resolve.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/bifurcations-of-stationary-measures-of-random-diffeomorphisms/FA3F52CFFE118376D68F47E96F1BBCF3
- Bounded-noise bifurcations on surfaces, supports as minimal forward invariant sets: https://pmc.ncbi.nlm.nih.gov/articles/PMC3248056
- Finitude of physical measures for random maps: https://arxiv.org/html/2209.08714
- Berger, emergence and non-typicality of finiteness of attractors: https://arxiv.org/abs/1609.08803
- Berger–Bochi, emergence and ergodic decompositions: https://ar5iv.arxiv.org/html/1901.03300

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Independent derivation.** A map whose basins have full measure and whose k attractors are transitive has at most k disjoint absorbing sets at every noise level. The reason is that each open absorbing set captures a basin point, and hence an attractor. T_f is monotone and bounded, so it is constant near 0. It is also C^0-robust on compact scale ranges. Density plus Baire then gives the claim. The submitted proof follows this route.

**Hypothesis.**
- (H) is the one-line claim with C^r-density in Diff^r(M) and transitive attractors. A secondary source (openproblemgarden search excerpt) says: "There is a dense set D ⊂ Diff^r(M) such that ∀f ∈ D exhibit a finite number of attractor whose basins cover Lebesgue almost all ambient space M".
- I know from memory that Palis uses compact transitive invariant sets and C^r density with r ≥ 1. I could not confirm this in the Numdam PDF, because it was unreadable to my fetch tool.
- A dense two-sided orbit is a weak form of transitivity. No SRB measure or stochastic stability is assumed, so I see no strengthening. (H') covers the reading by measures (arXiv 1706.08684 states the conjecture in terms of finitely many invariant measures).

**Step 1.** Correct.
- M is absorbing, so T ≥ 1.
- Ball volumes are bounded below.
- A t-absorbing set is t'-absorbing for t' ≤ t, so T is nonincreasing.

**Step 2.** Correct. For d(f(y), g(y)) ≤ δ, B(g(y), t) ⊂ B(f(y), t+δ) ⊂ S. The other inequality is symmetric and needs t−δ > 0, which is assumed.

**Step 3.** Correct.
- S' is open and absorbing, and f(cl S') ⊂ S'. I checked this by uniform continuity.
- (H): ω(x_a) is nonempty and lies in K_a ∩ A_i. The dense orbit hits S_a' and S_b' at some integer times, possibly negative. Forward invariance puts f^N(a) in both for large N, a contradiction. A two-sided orbit suffices.
- (H'): the single initial term i = 0 may lie outside K_a, but its weight 1/n vanishes. Portmanteau for closed K_a gives μ(K_a) = 1.
- A basin of full volume meets each nonempty open set, since the volume has full support.

**Step 4.** Correct.
- Since ε < ε_0/2 and δ = ρ(ε)/2 ≤ ε/2, we get t+δ ≤ 3ε/2 < ε_0 and t−δ ≥ ρ(ε)/2 > 0, also when ρ(ε) = ε.
- ω nondecreasing and unbounded gives ω(1/ε) ≥ c for small ε.
- The C^0 closeness condition contains a C^r neighborhood of f, so F ⊂ int U_j.
- Choosing δ after ε is legitimate, because U_j is a union over ε.
- Diff^r(M) is Baire for 1 ≤ r ≤ ∞, being open in the completely metrizable C^r(M,M).

**Step 5.** Correct.
- Metric spheres are null: the distance function is Lipschitz with |∇d| = 1 a.e., while its gradient vanishes a.e. on a level set. Hence P is Feller.
- Existence on cl S_a' and λ_a(S_a') = 1 follow as stated.
- The density bound h_a(w) ≥ λ_a{y : d(f(y), w) < ε} uses m(B) ≤ 1, which is fine for normalized volume.
- h_a > 0 on the open set V_a, so V_a ⊂ supp λ_a and V_a is absorbing. Mutual singularity makes the V_a disjoint. The bound holds for every finite subfamily, so the number of ergodic measures is finite.

**Step 6.** Correct.
- Distinct sink orbits have disjoint trapping neighborhoods. The compactness distance makes them ε-absorbing for all small ε.
- G ∩ 𝒩 is residual in the open set 𝒩, so the corollary is a generic statement.

**Surrounding claims.**
- ρ(ε) = exp(−exp(1/ε)) ≤ ε holds for all ε > 0.
- The refutation strategy is correct: G meets every nonempty open set, and T_f(ε_j) = c_j ≤ ω(1/ε_j) contradicts the strict inequality eventually.
- The remark about monotonicity and plateaus is heuristic motivation and is not used.
- The title's "slowly growing" should be read as the upper bound on c_j. Divergence is claimed only in the corollary.

**Counterexample search.** I looked at the following and found no failure:
- M disconnected, or ε larger than the diameter (balls become components or M).
- The identity map: T_f is the number of components, and no contradiction arises.
- Overlapping attractors A_i, or A_i contained in boundaries of absorbing sets. Absorbing sets are replaced by S', with ω(x) inside the open S'.
- Permuted cyclic components.
- ρ(ε) = ε.

**Novelty searches.** I searched for:
- Palis finitude combined with random noise and the number of stationary measures.
- Araújo's random maps and Newhouse sinks as noise tends to 0.
- Finite-resolution, pseudo-orbit and emergence counting.

Closest item: Araújo proves finitely many physical stationary measures at fixed noise and instability of infinitely many sinks under noise. I found no conditional generic plateau theorem for the number of noisy stationary states. The search was not exhaustive.

URLs:
- [Palis, Astérisque 261](https://www.numdam.org/item/AST_2000__261__335_0.pdf) (found, text unreadable)
- [Open Problem Garden](https://garden.irmacs.sfu.ca/op/jacob_palis_conjecture_finitude_of_attractors_dynamical_systems) (search excerpt only, page fetch failed)
- [Araújo, Attractors and Time Averages for Random Maps](https://arxiv.org/abs/math/0607433) (abstract read)
- [Infinitely Many Stochastically Stable Attractors](https://arxiv.org/pdf/math.DS/0607434) (search excerpt)
- [Random perturbations of codimension one homoclinic tangencies in dimension 3](https://arxiv.org/pdf/math/0204266) (search excerpt)
- [Finiteness of partially hyperbolic attractors](https://arxiv.org/pdf/1706.08684) (search excerpt)
