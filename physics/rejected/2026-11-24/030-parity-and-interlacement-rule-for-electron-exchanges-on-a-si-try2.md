# Parity and interlacement rule for electron exchanges on a single world line

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

I fix a kinematic formulation.

**H.** In every admissible history, all electron and positron segments belong to one connected oriented curve. Forward-in-time parts are electrons, and backward-in-time parts are positrons. The curve is either closed, or open with its two ends outside all regions considered below.

H assigns no amplitudes, statistics or probabilities. An open curve is treated as closed by formally joining its two ends. This changes none of the statements below.

## Result

**Setting.** Take one admissible history and n ≥ 1 disjoint spacetime regions ("labs"). The curve crosses each lab in exactly two strands, so each lab has two entry points and two exit points, with orientation taken along the curve. A **swap** in lab i keeps these four points but joins each entry to the other exit. Swapping the labs in S ⊆ {1,...,n}, with everything outside the labs fixed, gives a new history h(S). The starting history is h(∅).

Follow the starting curve once around. Each lab is visited twice. Let A be the symmetric 0/1 matrix with A_ii = 0, and A_ij = 1 exactly when the visits to i and j alternate (cyclic order i j i j).

**Main claim.** h(S) satisfies H if and only if det A[S] = 1 mod 2, where A[S] is the submatrix on S and det A[∅] = 1.

**Corollary 1 (parity).** Any two admissible histories in this family differ by an even number of swaps. At most 2^(n-1) of the 2^n histories are admissible. A lone swap is never admissible.

**Corollary 2 (no independent choice).** If the admissible family is a product of independent choices, one per lab, then it contains only h(∅).

Example, n = 2: a swap in one lab alone is forbidden. The double swap is admissible exactly when the visits alternate along the line, 1 2 1 2.

## Why it matters

A swap covers two cases.

- Two electrons enter and two leave: the swap interchanges which incoming electron continues as which outgoing one.
- An electron and a positron enter and an electron and a positron leave: the swap interchanges "the line scatters through" with "the incoming pair joins up and a new pair is created". The directed entry points are the incoming electron and the outgoing positron. The exit points are the outgoing electron and the incoming positron.

With the exterior fixed, the single-line condition therefore ties such alternatives together across labs, including spacelike separated ones. The tie depends only on the order in which the line visits the labs. This is a constraint on histories. No measurable correlation is claimed.

## Logic

1. **Counting curves.** Outside the labs nothing changes, and no closed curve lies wholly outside them, because h(∅) is one curve that visits them. A swap creates no endpoints. Hence h(S) is a set of closed curves, and H holds exactly when there is one.

2. **One swap.** If i is visited twice on one curve, the curve is the cyclic word i X i Y. After the swap, arrival at the first visit leaves as the second. The result is two closed curves, one containing X and one containing Y.

3. **Two alternating swaps.** Let A_ij = 1 and write the curve as i P j Q i R j T, where P, Q, R, T are segments that may contain visits to other labs. After both swaps:
 - the arrival at i ending T leaves along R;
 - R ends at j and leaves along Q;
 - Q ends at i and leaves along P;
 - P ends at j and leaves along T;
 - T returns to the start.

 The result is one curve, with cyclic segment order R Q P T. This is the old cyclic order P Q R T reversed, while the order inside each segment is unchanged.

4. **New alternation matrix.** For k, l other than i, j, the claim is

 A'_kl = A_kl + A_ki A_jl + A_kj A_il (mod 2).

 Label the segments P = (1,0), Q = (1,1), R = (0,1), T = (0,0). The entries record membership in P∪Q (one side of i) and in Q∪R (one side of j). The vector v_k = (A_ki, A_kj) is the mod 2 sum of the labels of the two segments holding the visits to k. The extra term is the determinant of v_k and v_l. It equals 1 exactly when v_k and v_l are nonzero and distinct. The cases are:
 - **v_k = 0.** Both visits to k lie in one segment, whose internal order is unchanged. Alternation with l depends only on whether exactly one visit to l lies between them, so it is unchanged. The case v_l = 0 is the same.
 - **v_k = v_l ≠ 0, same pair of segments.** Two segments have only one cyclic order, so nothing changes.
 - **v_k = v_l ≠ 0, different pairs.** The pairs are complementary: {P,T} and {Q,R}, or {P,Q} and {R,T}, or {P,R} and {Q,T}. Whether complementary pairs alternate is unaffected by reversing the cyclic order of the four segments. Nothing changes.
 - **v_k, v_l nonzero and distinct.** The pairs share exactly one segment. Alternation is fixed by the order of the two visits inside the shared segment (unchanged) and by the cyclic order of the three segments involved (reversed). It flips.

5. **Induction on |S|.** The claim holds for S = ∅.
 - **No alternating pair in S, S nonempty.** The matrix A[S] is zero, so its determinant is 0. Choose a visit-to-visit arc of some lab in S that contains the fewest S-visits. By non-alternation it contains both or neither of the visits of every other lab in S, so by minimality it contains none. Swapping this lab splits off a loop without further S-visits, which no remaining swap can rejoin. Hence h(S) has more than one curve, as claimed.
 - **An alternating pair i, j in S.** Perform those two swaps first. By steps 3 and 4 the result is one curve with matrix A', with |S| - 2 swaps left. The formula in step 4 is the Schur complement over the two-element field of the block [[0,1],[1,0]], which has determinant 1 and is its own inverse. Thus det A[S] = det A'[S without i, j] mod 2. The induction hypothesis completes the proof of the main claim within the stated setting.

6. **Corollary 1.** Over the integers, a symmetric zero-diagonal 0/1 matrix is congruent mod 2 to an antisymmetric integer matrix (reverse the signs below the diagonal). An antisymmetric matrix of odd size has zero determinant. So det A[S] is even when |S| is odd, and every admissible S has even size. Two even sets have an even symmetric difference. There are 2^(n-1) even subsets.

7. **Corollary 2.** If a product family allowed both options in some lab i, it would contain S and S with i added or removed. Their sizes differ by one, which contradicts Corollary 1. So each lab has one option, and since h(∅) is admissible it is the only member.

8. **Checks.**
 - **Dimensions.** All quantities are counts or elements of the two-element field, hence dimensionless.
 - **n = 1.** A = (0), so the swap is forbidden, in agreement with step 2.
 - **n = 2.** For S = {1,2}, det A[S] = -A_12² = A_12 mod 2. If A_12 = 1, step 3 gives one curve. If A_12 = 0, two successive splittings give three curves.
 - **No alternations (A = 0).** Only h(∅) survives.
 - **All pairs alternate.** A has ones off the diagonal. Its determinant on m labs is (m-1)(-1)^(m-1), which is odd exactly for even m. So every even S is admissible, and the bound 2^(n-1) is reached.
 - **Existing evidence.** H here restricts line connectivity, which ordinary electron measurements do not record because the external data of h(∅) and h(S) at each lab are the same. The result predicts no cross section, and no experimental bound constrains it directly. Observed exchange interference, as in Møller scattering, is neither derived nor contradicted: this kinematic H supplies no amplitudes, and the exterior is held fixed here only as a comparison device.

## Where the hypothesis is used

It enters in step 1, where admissible means exactly one curve. If any number of curves is allowed, all 2^n histories h(S) are admissible, lone swaps included. The determinant criterion and both corollaries then fail for every n ≥ 1.

## Extra inputs

- Electron and positron lines are continuous oriented curves with no endpoints inside the labs (standard picture of the hypothesis).
- The reconnection points are unambiguous, so "which entry joins which exit" is well defined for each history (assumed).
- Each lab contains exactly two strands, with no other part of the curve inside it. Each swap is an available alternative with the same endpoints (assumed; no dynamics is used to justify it).
- The exterior of the labs is the same in all compared histories (assumed).
- Schur complement determinant identity over the two-element field, and vanishing of odd-size antisymmetric determinants (standard).
- The link between circuit counts and an interlacement matrix over the two-element field is a known kind of combinatorial result (Cohn and Lempel). The needed case is derived above, so it is not used as an unproved input. What is proposed as possibly new is its application to one-electron histories. No literature search was made.

## Weakest step

The weakest step is the physical reading, not the combinatorics. In quantum theory the connection inside a lab is generally not an observable, and alternatives are summed with the exterior not held fixed. The result therefore constrains individual world-line histories under the stated formulation. Turning it into a measurable prediction would need a rule for amplitudes and for summing over exteriors, which H does not supply.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: KNOWN
NOTES:

**Summary.** I found no error in the combinatorics. INVALID rests on gaps against the stated standard: an undeclared strengthening of the hypothesis, a main claim that restates a known theorem, and an incomplete check against existing constraints. Calling it VALID would require treating these as presentation issues. I do not, because the instructions make them explicit criteria.

**Steps checked**

- **Step 1: correct.** Outside arcs are unchanged, swaps create no endpoints, and no closed component avoids the labs. Closing an open curve by joining its ends is harmless, since a swap on an open curve gives one open component plus loops.
- **Step 2: correct.** The word i X i Y splits into X and Y.
- **Step 3: correct.** I re-traced it as T→R→Q→P→T, so the new cyclic order is R Q P T, the reverse of P Q R T.
- **Step 4: correct.**
  - The labels are right, and v_k is the label sum.
  - The pairs with equal nonzero sum are {P,T}/{Q,R} for (1,0), {P,Q}/{R,T} for (0,1) and {P,R}/{Q,T} for (1,1).
  - Distinct nonzero vectors share exactly one segment, and reversing three segments flips alternation. Example: a contains "k l", and order a b c with k in b and l in c gives k l k l. Order a c b gives k l l k.
  - A'_kk = 0, as required.
- **Step 5: correct.**
  - The innermost-arc argument works in the non-alternating case.
  - In the alternating case, D B⁻¹ Dᵀ has entries A_ki A_jl + A_kj A_il, and det B = 1 mod 2. Strong induction closes.
- **Steps 6–7: correct.** Corollary 1 is also immediate without any determinant. Each swap composes the successor permutation with one transposition and flips its sign, and "one cycle" fixes the sign. Corollary 2 follows in one line.
- **Step 8, algebra: correct.** det(J−I) = (m−1)(−1)^(m−1). The n = 1, n = 2 and A = 0 checks are right. Dimensions are trivial.
- **Cited facts: they exist and are used correctly.** These are the Schur complement over GF(2), the odd antisymmetric determinant, and Cohn–Lempel (J. Combin. Theory A 13 (1972) 83–89).

**Defects**

1. **The hypothesis is strengthened, and this is not declared as an extra input.**
   - The supplied claim concerns the actual electrons: they are one particle on one world line. The submission's H instead says "in every admissible history", so it constrains counterfactual alternatives.
   - If the single line is only a fact about the actual history, nothing follows about h(S) for S ≠ ∅. The main claim and both corollaries lose their physical content.
   - The whole result therefore needs the added premise that the one-line property is law-like and selects among alternatives with a fixed exterior.
   - This premise appears under "Hypothesis assumed", not under "Extra inputs". The task requires it to be separate.

2. **The main claim is a restatement of a known theorem.**
   - Cohn–Lempel, as Theorem 1 in Traldi (arXiv 0903.4405), says: for a full cycle σ and disjoint transpositions, the number of orbits of σσ₁…σ_k is 1 + (GF(2) nullity of the interlace matrix).
   - The main claim is exactly the nullity-zero case: one orbit if and only if det A[S] = 1 mod 2.
   - H enters only as the definition "admissible = one orbit". The "Where the hypothesis is used" section confirms this. With the labels electron, positron and lab removed, nothing in the derivation changes.
   - The submission credits Cohn and Lempel only as "a known kind of combinatorial result". It is the same result.

3. **The consistency check with existing constraints is incomplete.**
   - The hypothesis statement names the relevant constraint: near-equal electron and positron numbers on each time slice, against electron-dominated matter. The submission never mentions it.
   - A closed curve gives zero net number on a slice it crosses transversally. An open curve gives at most ±1. Labs with two incoming electrons therefore need compensating positron segments in the fixed exterior, which is not stated.
   - Møller interference is declared "neither derived nor contradicted" without analysis. For n = 1 at fixed exterior, exactly one of direct and exchange is admissible, so the two terms never share an exterior. Whether interference survives the sum over exteriors is the substantive question. Declaring "nor contradicted" is unsupported.

4. **A minor false statement.** "A swap covers two cases" is incomplete. Two entries and two exits also allow e⁺e⁺→e⁺e⁺. The setting as stated further permits 3→1, 1→3, 4→0 and 0→4 external lines. The theorem is unaffected.

**Searches**

I searched for: the one-electron universe with exchange parity, connectivity or interlacement; the one-electron universe with single-loop path integrals and reconnection; its use to derive fermion antisymmetry or permutation parity; Cohn–Lempel; and the Traldi circuit–nullity formula.

- The mathematical result is published, hence KNOWN.
- I found no paper applying it to the one-electron universe, so only that relabelling may be new. I did not open the near-miss one-electron papers in full.

**Closest prior work**

- Cohn and Lempel 1972: https://api.openalex.org/works/doi:10.1016%2F0097-3165%2872%2990010-6 (bibliographic record; original text not read)
- Traldi, "Binary nullity, Euler circuits and interlace polynomials", which states the equality: https://arxiv.org/abs/0903.4405 and https://ar5iv.labs.arxiv.org/html/0903.4405
- Moran, "Chords in a circle and linear algebra over GF(2)", an alternative proof: https://cris.haifa.ac.il/en/publications/chords-in-a-circle-and-linear-algebra-over-gf2/
- Traldi, "Circuit partitions and signed interlacement in 4-regular graphs": https://ar5iv.labs.arxiv.org/html/1607.04233
- Physical side, no interlacement result seen in search summaries:
  - https://en.wikipedia.org/wiki/One-electron_universe
  - https://arxiv.org/pdf/1402.6158
  - https://arxiv.org/html/2309.14375
  - https://arxiv.org/pdf/quant-ph/0109092
  - https://www.researchgate.net/publication/392919292_Causality_and_the_Single_Electron_Universe
  - https://interfaceboundary.pages.dev/downloads/notes/electron-identity-and-topology.pdf (self-published)
