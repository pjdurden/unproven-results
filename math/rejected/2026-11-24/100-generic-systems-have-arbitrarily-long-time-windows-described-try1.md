# Generic systems have arbitrarily long time windows described by very few statistical fates

- Hypothesis: #100 Palis global finitude conjecture ([file](../../hypotheses/100-palis-global-finitude-conjecture.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

Let M be a closed connected smooth Riemannian manifold, let m be its Riemannian volume normalized to m(M) = 1, and fix r in {1, 2, ..., ∞}. Let Diff^r(M) carry the C^r topology.

For a diffeomorphism f, write e_n^f(x) = (1/n) Σ_{0≤i<n} δ_{f^i(x)}. Let W be the 1-Wasserstein distance on the space P(M) of Borel probability measures. It metrizes the weak* topology because M is compact. The basin of μ in P(M) is B_f(μ) = {x : e_n^f(x) → μ}.

**Formulation used, (H).** The set F of f in Diff^r(M) admitting finitely many measures μ_1, ..., μ_k (each carried by an attractor) with m(B_f(μ_1) ∪ ... ∪ B_f(μ_k)) = 1 is dense in Diff^r(M).

Palis's conjecture includes the requirement that each attractor support a physical (SRB) measure. That is the sense of "basin" fixed here. The stochastic stability part of the conjecture is not used.

## Result

**Definition.** For integers 1 ≤ N ≤ N' and ε > 0, let Q_f(N, N', ε) be the least k for which there exist μ_1, ..., μ_k in P(M) such that

m{x : there is one i with W(e_n^f(x), μ_i) < ε for all N ≤ n ≤ N'} > 1 − ε.

Put Q = ∞ if there is no such k. The index i may depend on x, but not on n in the window.

**Theorem (assuming (H)).** Let L : ℕ → ℕ satisfy L(N) ≥ N (growing as fast as desired), and let ω : (0, ∞) → (0, ∞) be nondecreasing and unbounded (growing as slowly as desired). Then there is a residual set G in Diff^r(M) such that every f in G has sequences N_j → ∞ and ε_j → 0 with

Q_f(N_j, L(N_j), ε_j) ≤ ω(1/ε_j) for all j.

**Corollary (assuming (H)).** Let M be a surface, let 2 ≤ r < ∞, and let 𝒩 in Diff^r(M) be a nonempty open set with a residual subset of diffeomorphisms having infinitely many sinks. Then for generic f in 𝒩, the sequences above satisfy

Q_f(N_j, L(N_j), ε_j) → ∞ and Q_f(N_j, L(N_j), ε_j) ≤ ω(1/ε_j).

## Why it matters

The hypothesis concerns only a dense set, which can be meager. In a Newhouse domain, generic systems have infinitely many sinks. The theorem transfers a trace of finitude to generic systems:

- At infinitely many scales, all but ε of phase space looks frozen, up to ε, into at most ω(1/ε) fates throughout a window [N, L(N)], for example with L(N) an exponential tower of height N.
- In Newhouse domains the number of fates must diverge, but along suitable scales it diverges more slowly than any prescribed rate.

Compactness of P(M) alone bounds the number of fates only by the ε-covering number of P(M). It also gives no persistence over a long window.

A refutation strategy follows: if, for some L and ω, an open set of systems satisfies Q_f(N, L(N), ε) > ω(1/ε) for all large N and all small ε, then (H) is false.

## Logic

1. **Setup.** Choose s_k ≥ 1 with ω(s_k) ≥ k, which is possible because ω is unbounded. If 0 < ε ≤ 1/s_k, then ω(1/ε) ≥ k by monotonicity. For j ≥ 1, let U_j be the set of f for which there exist N ≥ j, k ≥ 1, 0 < ε < min(1/j, 1/s_k), and μ_1, ..., μ_k in P(M) with m(S_f) > 1 − ε. Here S_f = {x : h_f(x) < ε} and h_f(x) = min_i max_{N≤n≤L(N)} W(e_n^f(x), μ_i).

2. **U_j is open.** Let f be in U_j with data N, k, ε, (μ_i).
   - Pairing δ_{f^i(x)} with δ_{g^i(x)} gives W(e_n^f(x), e_n^g(x)) ≤ max_{0≤i<n} d(f^i(x), g^i(x)). Hence |h_f(x) − h_g(x)| ≤ max_{0≤i<L(N)} d(f^i(x), g^i(x)).
   - The right side tends to 0 uniformly in x as g → f in C^0, since only finitely many iterates occur.
   - Similarly h_f is continuous in x, so S_f is open. By inner regularity there is a compact K in S_f with m(K) > 1 − ε. Then max_K h_f < ε.
   - So h_g < ε on K for all g sufficiently C^0-close to f, hence for all g in a C^r neighborhood of f. Thus m(S_g) ≥ m(K) > 1 − ε with the same data, and g is in U_j.

3. **F is contained in U_j.** Let f be in F, with measures μ_1, ..., μ_k as in (H). Put ε = (1/2) min(1/j, 1/s_k).
   - Let E_N = {x : there is i with W(e_n^f(x), μ_i) < ε for all n ≥ N}. These sets are Borel and increase with N. Their union contains the union of the basins, which has full measure.
   - So m(E_N) > 1 − ε for some N ≥ j. Since E_N is contained in the set S_f formed with this N, f is in U_j. The length L(N) plays no role here, because the condition defining E_N holds for all n ≥ N.

4. **Residual set.** By (H) and steps 2 and 3, each U_j is open and dense. Hence G = ∩_j U_j is residual, and it is dense since Diff^r(M) is a Baire space. For f in G, membership in U_j provides N_j ≥ j, k_j, and ε_j < min(1/j, 1/s_{k_j}), with Q_f(N_j, L(N_j), ε_j) ≤ k_j ≤ ω(1/ε_j). This proves the theorem.

5. **Corollary.** Let f be in G ∩ 𝒩 with infinitely many sinks. Such f are generic in 𝒩. Write Q_j = Q_f(N_j, L(N_j), ε_j), which is finite by step 4. Fix p ≥ 2 and choose p distinct sink orbits with uniform periodic orbit measures ν_1, ..., ν_p. These have disjoint supports, so η = min_{a≠b} W(ν_a, ν_b) > 0.
   - The topological basin B_a of the a-th sink orbit is open and nonempty, and e_n^f(x) → ν_a on B_a. Let β = min_a m(B_a) > 0.
   - Pointwise convergence implies convergence in measure. So for all large j, the set T_a = {x in B_a : W(e_{N_j}^f(x), ν_a) < η/4} has measure greater than β/2 for every a. Also, for all large j, ε_j < min(β/2, η/4).
   - Take any family μ_1, ..., μ_q realizing Q_j = q. Its good set has measure greater than 1 − ε_j > 1 − β/2, so it meets T_a. A point in the intersection, with n = N_j, gives an index i(a) with W(μ_{i(a)}, ν_a) < ε_j + η/4 < η/2.
   - If i(a) = i(b) with a ≠ b, then W(ν_a, ν_b) < η, a contradiction. So a ↦ i(a) is injective and Q_j ≥ p for all large j.

   As p was arbitrary, Q_j → ∞. The upper bound is the theorem. ∎

## Where the hypothesis is used

It is used only in step 4, through step 3, to make every U_j dense. Both parts of it matter:

- **Almost everywhere convergence to the μ_i** gives persistence over the window [N, L(N)], for arbitrary L.
- **Finiteness of k** allows ε to be chosen after k, which gives the bound ω(1/ε) for arbitrarily slow ω.

Openness of U_j and the lower bound Q_j → ∞ do not use the hypothesis.

## Extra inputs

- Baire category theorem, and the fact that Diff^r(M) is a Baire space for 1 ≤ r ≤ ∞ (standard: it is open in the completely metrizable space C^r(M, M)).
- The Wasserstein distance W metrizes the weak* topology on P(M) for compact M (standard).
- Inner regularity of finite Borel measures on compact metric spaces, and continuity from below of measures (standard).
- Convergence almost everywhere implies convergence in measure on finite measure spaces (standard).
- Only to show that the corollary is not vacuous: Newhouse's theorem on infinitely many sinks (standard). If a C^r surface diffeomorphism, r ≥ 2, has a dissipative saddle periodic point with a homoclinic tangency, then arbitrarily near it there are open sets in which diffeomorphisms with infinitely many sinks are residual. The corollary itself takes 𝒩 as given.

## Weakest step

The interpretive choice in (H) that basins are statistical basins of physical measures. If "attractor" meant only a topological attractor, with no convergence of time averages, step 3 would fail. Within the fixed formulation, the point needing most care is the openness in step 2. It works because, although L(N) may be huge, it is a fixed finite number once f and N are fixed. The theorem makes no claim about all scales or all times: it concerns only a sequence (N_j, ε_j) depending on f, and it gives no bound on how sparse that sequence is.

## Check report (separate AI call)
VERDICT: INVALID

NOVELTY: NOT FOUND

NOTES:

**Fatal point: (H) is stronger than the hypothesis allowed.**
- The granted hypothesis says that systems with finitely many attractors, whose basins cover almost all of M, are dense. It mentions no measures and no convergence of time averages. The "Why wild" line speaks of "statistical fates", but that is commentary, not the claim.
- The submission replaces this with (H): the statistical basins B_f(μ_i) of finitely many measures cover almost all of M. It justifies this by saying that Palis requires each attractor to support a physical (SRB) measure, and "that is the sense of 'basin' fixed here".
- That does not follow. Palis's statement has two separate parts:
  - the union of the basins of attraction B(A_i) has total probability;
  - each A_i supports a physical measure.
- Search extracts of Palis's 2005 paper and his ICTP slides show Birkhoff averages converging only for x in E ⊂ B(A) with m(E) > 0. Under that definition, the two parts give only m(B_f(μ_i)) > 0. They leave room for a positive-measure part of B(A_i) whose averages do not converge, or converge to other measures.
- The missing step is "for almost every x in B(A_i), e_n^f(x) → μ_i". It is neither proved nor cited. It is an additional ergodic assumption, sometimes called "no holes" or basin covering.
- Step 3 uses it essentially, when it says the union of the E_N "contains the union of the basins, which has full measure". With topological basins, E_N need not exhaust M, so F ⊂ U_j fails, and with it the density of U_j. The submission concedes this under "Weakest step": with a topological attractor, "step 3 would fail".
- The proof is therefore conditional on a strengthened hypothesis. The "refutation strategy" would refute only (H), not the conjecture as given.

Caveats:
- I could not read the primary PDFs; the fetcher returned compressed binary. The m(E) > 0 wording comes from search extracts, and the ICTP text was fragmented.
- Some later authors do state the conjecture with physical-measure basins covering full measure, which is (H). Examples are arXiv 1804.03328 and 2610.20946. If (H) is accepted as the hypothesis, I found no other fatal error.

**Step by step, granting (H)**
1. Setup: correct. s_k exists because ω is unbounded, and monotonicity gives ω(1/ε) ≥ k.
2. Openness of U_j: correct.
   - The coupling bound and the 1-Lipschitz property of min–max hold.
   - Only finitely many iterates occur, and the inner-regularity argument is sound.
3. F ⊂ U_j: correct under (H) only. This is the gap described above.
4. Baire argument: correct. Diff^r(M) is Baire for 1 ≤ r ≤ ∞, N_j ≥ j, and ε_j < 1/j.
5. Corollary: correct.
   - Distinct sink orbits give distinct measures with open basins.
   - Convergence in measure, the intersection of T_a with the good set, and injectivity of a ↦ i(a) all hold.
   - Newhouse's theorem is used only for non-vacuity.

Minor points:
- The refutation remark should say "nonempty open set". It should also state that the "large N, small ε" thresholds are joint, not ε-dependent in N.
- The theorem is a soft open–dense Baire transfer. The long window costs nothing because L(N) is a fixed finite number. It is short, but I do not consider it a restatement of (H).

**Novelty search**
- Searches covered: Palis conjecture statements and SRB/basin definitions; emergence (Berger, Berger–Bochi) and low emergence along subsequences of scales; Talebi's statistical instability; Baire-generic finite-time empirical measures.
- I did not find this windowed statement or an equivalent. The check is limited: the Berger–Bochi PDF was unreadable, and two long papers (2012.14462, 2610.20946) were read only in part.

Closest prior work and sources:
- Palis 2000: https://www.numdam.org/item/AST_2000__261__335_0.pdf
- Palis 2005: https://scispace.com/pdf/a-global-perspective-for-non-conservative-dynamics-3t2kxydi1a.pdf (search extract only; m(E) > 0 wording)
- Palis slides, ICTP: https://indico.ictp.it/event/a07159/session/2/contribution/2/material/0/0.pdf (search extract only)
- Talebi, openness and Baire arguments for empirical measures: https://arxiv.org/html/2012.14462v5
- Berger–Bochi, emergence: https://arxiv.org/pdf/1901.03300
- Emergence of partially hyperbolic skew-products: https://arxiv.org/html/2610.20946
- Pinheiro, states Palis with metrical attractors and treats almost-everywhere statistics as something "one can expect": https://ar5iv.labs.arxiv.org/html/2107.12498
- On the abundance of SRB measures, statistical-basin version of the conjecture: https://arxiv.org/pdf/1804.03328
- Attracting measures, separates positive-measure basins from basins of full measure near the support: https://arxiv.org/html/2506.02136
- Berger, robustly infinitely many sinks: https://arxiv.org/pdf/1411.6441
