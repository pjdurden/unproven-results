# A single closed electron world line cannot produce Pauli cancellation

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

I fix one precise formulation, as a sum over histories.

**H.** Every history contributing to the amplitude contains exactly one closed electron world line. It may zigzag in time, revisit states, and cross a time slice any number of times. Its weight is the one the standard theory gives to a single closed electron loop. Histories with zero, two, or more separate closed lines are excluded.

This is a dynamical reading: H restricts the sum over histories. A purely metaphysical reading, which leaves standard QED amplitudes untouched, is not addressed.

## Result

Setting: a finite spacetime lattice with Euclidean lattice QED. K[A] is the electron hopping matrix in a photon background A, and the standard electron factor is det(1 − K). A label x = (spacetime site, internal index) is one basis state. Let K' be K with row and column x deleted, r the row (K_xj), and c the column (K_jx), with j ≠ x. Define the first-return weight

R_x = K_xx + r (1 − K')^(-1) c.

**Main claim.** For every background A, the total weight of histories in which the electron line passes exactly m times through x is

- under H: −R_x^m / m, for every m ≥ 1;
- in the standard theory: det(1 − K') times (1, −R_x, 0, 0, ...) for m = 0, 1, 2, 3, ...

The standard theory cancels all multiple occupation of x. Under H, no such cancellation occurs. Double occupation has weight −R_x²/2, which is nonzero whenever R_x ≠ 0. Its ratio to single occupation is R_x/2 at fixed A, and ⟨R_x²⟩/(2⟨R_x⟩) after photon averaging, if ⟨R_x⟩ ≠ 0.

**Corollary.** Let the Bose partner be the theory of a commuting field with the same K, whose matter factor is 1/det(1 − K). Under H, the Fermi and Bose theories give identical normalized expectation values for every photon observable O[A], and for every observable obtained by differentiating with respect to sources in K, whenever the normalizing sum is nonzero. One closed line carries no information about its own statistics.

## Why it matters

The one-electron idea is attractive because it explains why electrons are identical. In this formulation, it explains identity but removes exclusion. Pauli cancellation is a cancellation between histories with different numbers of separate closed lines, so a sum restricted to one line lacks it. Exclusion must then be added as an independent rule, or multi-line histories must be readmitted.

## Logic

1. **Expansion in closed lines.** As a formal power series in K,

 det(1 − K) = exp[ −Σ_{n≥1} tr(K^n)/n ].

 The trace tr(K^n) sums over closed n-step walks with a marked starting step. The factor 1/n removes the choice of starting step. Expanding the exponential to order L gives L separate closed lines, with sign (−1)^L and factor 1/L! for unordered lines.

2. **Impose H.** Keep only L = 1:

 W_F = −Σ_{n≥1} tr(K^n)/n.

 Every walk, however tangled and whichever labels it repeats, enters with the same statistics sign, −1.

3. **Count passes through x.** Cut a walk with m ≥ 1 passes into m excursions, each leaving x and first returning to x. The sum of the weights of one excursion is K_xx + Σ_{k≥0} r K'^k c = R_x. Walks based at x with exactly m passes therefore sum to R_x^m.

4. **Remove the base point.** For fixed n and m, count pairs (walk with arbitrary marked start, chosen pass through x). Each walk has m passes. Conversely, each walk based at x gives n pairs, one for each marked starting step. Thus m × (sum over marked walks) = n × (sum over x-based walks). Dividing by mn, the weights including 1/n sum to R_x^m/m. With the sign from step 2 this gives −R_x^m/m.

5. **Standard theory.** To track passes, multiply row x of K by a counting variable s. Each pass through x then contributes one factor s. The Schur determinant identity gives

 det(1 − K_s) = det(1 − K') (1 − s R_x).

 This is linear in s, so the coefficient of s^m vanishes for m ≥ 2, summed over all L. Taking the logarithm gives log det(1 − K') − Σ_m s^m R_x^m/m, which confirms step 4 independently.

6. **Cancelling partners.** Take one closed line passing twice through x and exchange its two outgoing continuations there. The product of hopping factors is unchanged, because both continuations start from the same label. The oriented line splits into exactly two closed lines, because composing a single cycle with a transposition of two of its elements yields two cycles. The sign changes from −1 to +1. At m = 2, the one-line contribution relative to det(1 − K') is −R_x²/2. The contribution of two lines each passing once is (1/2)(−R_x)² = +R_x²/2. They cancel exactly, and H deletes the second term.

7. **Photon averaging.** With any A-dependent photon weight that does not itself contain electron loops, the m-pass weight is −⟨R_x^m⟩/m. The ratio for m = 2 to m = 1 is ⟨R_x²⟩/(2⟨R_x⟩).

8. **Corollary.** 1/det(1 − K) = exp[ +Σ tr(K^n)/n ], so its one-line part is W_B = −W_F for every A and every source. Then ⟨O W_B⟩/⟨W_B⟩ = ⟨O W_F⟩/⟨W_F⟩. The same holds with source derivatives acting on W, since the overall sign cancels.

9. **Checks.**
 - Dimensions: K, R_x, s, and all weights are dimensionless.
 - One-state limit, K = z: R = z. The standard factor is 1 − z, with no z² term. Under H the sum is −z − z²/2 − ..., and the z² term survives. This also shows the effect is not identically zero.
 - Dilute limit, R_x → 0: double occupation becomes negligible relative to single occupation, and the leading single-pass terms differ only by the factor det(1 − K').
 - Existing evidence: the Pauli principle is well supported. The result shows that H, in this dynamical form and with no added exclusion rule, lacks the standard mechanism for it. I derive no numerical bound on any continuum observable.

## Where the hypothesis is used

It enters in step 2, where only L = 1 is kept. Without it, step 5 applies: all m ≥ 2 weights vanish, and Fermi and Bose theories differ, since det(1 − K) and 1/det(1 − K) are not proportional as functions of A. Steps 4 and 8 both fail if L = 2 histories are readmitted.

## Extra inputs

- Finite-lattice regularization, with electron factor det(1 − K[A]) after a constant normalization (standard).
- Identity det(1 − K) = exp[tr log(1 − K)], as a formal power series. Read numerically, the series requires spectral radius below 1 for K and K' (standard; convergence assumed, for example by small hopping parameter).
- Schur determinant identity (standard).
- Cycle splitting under a transposition (standard).
- Closed-line boundary condition: the line has no endpoints (assumed).
- One-line histories keep their standard weights, including the local spin and gauge factors, and have no extra self-avoidance rule (assumed).
- The photon weight is the same for the Fermi and Bose cases and contains no additional electron loops (assumed).
- The Bose partner is a formal comparison theory. No claim is made that it is unitary or physically acceptable (assumed).

## Weakest step

The weakest step is the translation of Wheeler's picture into H, especially the assumption that a single line keeps its standard loop weight and has no self-avoidance rule. If self-avoidance at each label is added by hand, double occupation vanishes by fiat and the main claim no longer applies. Exclusion is then an input rather than a consequence of there being one line. The result is also a statement about Euclidean lattice weights at a spacetime label. These weights are not probabilities, and no continuum or real-time rate of Pauli violation is claimed.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

The algebra of the main claim is correct on its own terms. The result fails on three points: the conclusion drawn from the corollary, the step from "label passes" to "exclusion", and the stated use of the hypothesis. The check below is a derivation, not a proof.

**A. Steps that check out**

1. **Step 1:** det(1−K) = exp[−Σ tr Kⁿ/n] holds as a formal series. Correct.
2. **Steps 3 and 4:** Let S_{n,m} be the sum over marked closed walks of length n with m passes, and X_{n,m} the sum over walks based at x. Counting pairs gives m S_{n,m} = n X_{n,m}. With Σ_n X_{n,m} = R_x^m, this gives Σ_n S_{n,m}/n = R_x^m/m. Correct, including when excursions repeat.
3. **Step 5:** det(1−K_s) = det(1−K')·[1 − sK_xx − s r(1−K')⁻¹c] = det(1−K')(1−sR_x). The Schur identity exists and is applied correctly. Its logarithm reproduces step 4.
4. **Step 6:** A one-cycle composed with a transposition splits into two cycles. The m=2 terms, relative to det(1−K'), are −R²/2 for L=1 and +R²/2 for two lines passing once each. Extra lines that avoid x are already in det(1−K'). Correct.
5. **Step 7:** Correct under its stated photon-weight assumption.
6. **Dimensions and limits:** All weights are dimensionless. The one-state case 1−z against log(1−z) is correct, and so is the dilute limit.
7. **Step 8, as a formal identity:** With the *same* K, W_B = −W_F. Correct but immediate.

**B. Errors and gaps**

1. **The corollary's conclusion fails (step 8, and the sign claim in step 2).** The submission concludes that "one closed line carries no information about its own statistics". It uses a finite lattice but never states a temporal boundary condition.
   - On a finite Euclidean time circle, fermions are antiperiodic and bosons periodic. A single line winding w times is w particles on each slice, joined by a w-cycle permutation. The antiperiodic factor (−1)^w times the loop sign −1 gives (−1)^{w−1}, exactly the sign of that w-cycle. So one line does carry exchange statistics.
   - **Counterexample:** take one mode on N time sites with hop κ and z = κ^N.
     - Fermi (antiperiodic): det = 1+z, so W_F = log(1+z) = z − z²/2 + …
     - Bose (periodic): 1/(1−z), so W_B = −log(1−z) = z + z²/2 + …
     - The one-line sums are not proportional. A source coupled to z gives z∂_z ln W = 1 − z/2 + … for Fermi and 1 + z/2 + … for Bose. Both are normalized, with L=1 only.
   - The corollary survives only for a "Bose partner" that is given the fermion's K, including its boundary sign. That is a theory with the wrong statistics on the time circle. Fixing this requires a zero-temperature/infinite-time limit, a restriction to zero-winding lines, or the same boundary condition imposed by hand. None of these is listed under "Extra inputs".
   - Step 2's statement that "every walk … enters with the same statistics sign, −1" is therefore misleading. The winding part of the statistics sign is hidden inside K.

2. **Passes through a label are not shown to be occupation by electrons.** A pass can be on a forward or a backward segment. K mixes both, and x is one Dirac component in an arbitrary basis. So m=2 includes electron–positron passes, and R_x depends on the basis. No projection to electron states on a time slice is made. Pauli exclusion concerns same-slice, same-state electrons and antisymmetry of amplitudes. "Double occupation", the title, and "removes exclusion" therefore go beyond what is derived. The closing caveat (not probabilities, no rate) admits part of this, but the headline does not follow it.

3. **"Where the hypothesis is used" is wrong for step 4.** Step 4 is a combinatorial identity about single walks. It stays true for every L, so readmitting L=2 does not make it fail. What changes is the total m-pass weight. Also, "det and 1/det are not proportional" is asserted for all cases. It needs at least one A-dependent loop.

4. **The hypothesis is strengthened.** The given hypothesis is one zigzagging world line. H adds the following:
   - the line is closed;
   - histories with other line counts, including zero, are removed from a sum over histories;
   - each line has exactly the standard loop weight;
   - label revisits are allowed.

   Closedness and the standard weight are listed again as assumptions, yet they are built into H. Wheeler's line could be open, running from past to future infinity. The "no exclusion" outcome follows from the revisit rule plus the weight. A signed or self-avoiding rule reverses it, as the author concedes.

5. **Near-triviality.** H replaces det(1−K) with its first cumulant, log det(1−K). The main claim is then the Taylor series of log(1−sR) against 1−sR. The corollary is log(1/D) = −log D. The only substantive step is the interpretation, which is where B1 and B2 fail.

6. **Consistency with bounds.** No observable is computed, so nothing is compared with Pauli-violation limits. Saying the principle is "well supported" is not a check.

**C. Searches**

I searched for:
- the one-electron universe with Pauli exclusion and closed-loop statistics;
- Feynman's neglect of Pauli in intermediate states and the cancellation of violating terms;
- hopping expansions and cancellation of multiple occupation;
- single-worldline QED and the one-electron universe;
- loop measures, visit counts and determinants.

I read search summaries only, not the full papers. I found no paper stating this one-line m-pass result for Wheeler's picture. The ingredients have close prior work:

- Coutinho, Nogami and Tomio report Feynman's observation that Pauli-violating virtual processes of the same order cancel, and dispute its general validity. This is closest to step 6: https://arxiv.org/abs/quant-ph/9812073
- Hopping expansion of the fermion determinant, which turns into self-avoiding loops: https://arxiv.org/pdf/hep-lat/9811014
- Cancellation of terms with multiply occupied links: https://ar5iv.labs.arxiv.org/html/cond-mat/9811139
- Cancellation of self-intersecting terms: https://arxiv.org/pdf/hep-lat/9809176
- Le Jan, loop measure with −log det(I−P), weights tr(Pᵏ)/k, and loop-soup determinants: https://arxiv.org/abs/math/0612112
- Worldline QED as a many-body theory of worldlines: https://ar5iv.labs.arxiv.org/html/2206.04188
- Qualitative objection that one electron cannot produce antisymmetry, reported in a search summary that did not identify which page makes it. Informal discussions returned: https://www.physicsforums.com/threads/the-one-electron-universe-suggested-by-wheeler.1085314/ and https://lfyadda.com/the-one-electron-universe-revisited/
- Background: https://en.wikipedia.org/wiki/One-electron_universe

**Sources:** the URLs listed above.
