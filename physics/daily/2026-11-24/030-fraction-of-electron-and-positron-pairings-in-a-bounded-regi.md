# Fraction of electron and positron pairings in a bounded region excluded by a single world line

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed

I fix one kinematic formulation, about the actual history only.

**H.** All electron and positron segments of the actual history lie on one connected oriented curve. Parts traversed forward in time are electrons, and parts traversed backward in time are positrons. The curve is closed, or open with any ends outside the region considered below.

H supplies no amplitudes or probabilities, and it is not assumed to restrict unrealized alternatives.

## Result

**Setting.** Take a bounded spacetime region containing K pair creations and A annihilations, with n₋ electron entries and n₊ positron entries through its boundary. Let N₋ = K + n₋ and N₊ = K + n₊ be the numbers of electron and positron segments in the region, with both at least 1.

The positions and types of all these events are given, but not which segment start is joined to which segment end. A **pairing** is one choice of

- a bijection σ from the N₋ electron starts (creations and entries) to the N₋ electron ends (annihilations and exits), and
- a bijection τ from the N₊ positron starts to the N₊ positron ends.

Every start lies in the chronological past of every end of the same species, so all N₋! N₊! pairings are causally possible. At least one electron or positron segment exists elsewhere in the universe.

**Main claim.** Exactly the fraction

KA / (N₋ N₊)

of all pairings contains a closed loop inside the region. H excludes each of these as the actual pairing. Hence, whatever happens outside, at most the fraction

F = 1 - KA / (N₋ N₊)

of pairings is compatible with H.

**Corollary 1 (known positron connections).** If τ is known and joins j creations directly to annihilations inside the region, exactly the fraction j/N₋ of the electron pairings σ is excluded in this way, independently of any other detail of τ.

**Corollary 2 (last pair).** Under H, a region of this kind with no entries, K ≥ 1 and no exits cannot occur. If pairs are created in such a region with no entries, at least one electron and one positron must leave it.

## Why it matters

H is a statement about global connectivity. The result turns it into an exact count for a bounded region, using four event numbers and no knowledge of the exterior. When the pairing is unknown, it says how much of the unknown H removes. When there are no entries or exits, it forbids the event record itself.

F is a fraction of pairings. It is not a quantum probability.

## Logic

1. **Loops are excluded.** If a pairing has a closed loop inside the region, the loop is a whole connected component of the set of electron and positron segments. Another segment exists elsewhere, so there are at least two components, contradicting H.

2. **Form of a loop.** Follow the orientation. An electron segment runs from its start to its end. If that end is an annihilation, the curve continues backward in time along the positron that ends there. If that positron started at a creation inside, the curve continues along the electron starting there. A closed loop inside the region therefore uses only electrons that end at annihilations, and only positrons running from an inside creation to an inside annihilation.

3. **Reduction to permutations.** Fix τ. Let it contain j positrons from creations c₁,...,c_j to annihilations a₁,...,a_j. Give electron start c_i and electron end a_i the same marked label i. Label the other N₋ - j electron starts and the other N₋ - j electron ends by the same unmarked labels, in any order. Then σ becomes a permutation of N₋ labels, each occurring once. By step 2, a closed loop exists exactly when this permutation has a cycle made only of marked labels. The arbitrary labeling of unmarked ends does not matter, because a path reaching one of them is not closed inside the region.

4. **Counting permutations without a marked cycle.** Start with any of the (N₋ - j)! permutations of the unmarked labels. Insert the marked labels one at a time in a fixed order. When s labels are present, the new label becomes a fixed point (1 way) or is inserted immediately after an existing label in its cycle (s ways). Each permutation of N₋ labels arises exactly once. A cycle of marked labels only arises exactly when some marked label is inserted as a fixed point: the first inserted member of such a cycle must be one, and later insertions add only marked labels to it. Conversely, a marked fixed point stays in a cycle of marked labels only. The loop-free fraction is therefore the product over s = N₋ - j,...,N₋ - 1 of s/(s+1), which telescopes to (N₋ - j)/N₋. If j = N₋, the factor s = 0 correctly gives zero. This proves Corollary 1.

5. **Average over τ.** For uniform counting of bijections from N₊ positron starts to N₊ ends, a given creation is joined to a given annihilation in a fraction 1/N₊ of them. Summing over the KA creation-annihilation pairs, the mean of j is KA/N₊. Since step 4 is linear in j, averaging gives an excluded fraction KA/(N₋N₊). With step 1 this proves the main claim. No assumption about the exterior is used, so F is an upper limit on the compatible fraction.

6. **Corollary 2.** No entries and no exits give N₋ = N₊ = K = A. Then KA/(N₋N₊) = 1, so every pairing is excluded. With no entries, the numbers of electrons and positrons leaving both equal K - A. They cannot be zero, so each is at least one.

7. **Checks.**
 - **Dimensions.** All quantities are counts, and F is dimensionless. Since K and A are each at most N₋ and at most N₊, 0 ≤ F ≤ 1.
 - **No creations or no annihilations.** F = 1. No loop is possible, as required.
 - **K = A = 1, n₋ = n₊ = 1.** There are two σ and two τ. A loop needs the created electron and the created positron both to end at the one annihilation, which is 1 of 4 pairings. The formula gives KA/(N₋N₊) = 1/4.
 - **Two created pairs, two annihilations, two entering electrons, no entering positrons.** N₋ = 4, N₊ = 2, so F = 1 - 4/8 = 1/2. Directly, j = 2, and the insertion product is (2/3)(3/4) = 1/2.
 - **Many spectators.** At fixed K and A, F tends to 1 as N₋ or N₊ grows.
 - **Charge conjugation.** F is symmetric under exchange of N₋ and N₊.
 - **Current conservation.** The electron exits number N₋ - A and the positron exits N₊ - A, so the net number entering, n₋ - n₊, equals the net number leaving. The total flux through the boundary is zero, as a curve with no ends inside requires.

8. **Consistency with existing constraints.** On a time slice spanning all space and crossed transversally, H gives electron minus positron number 0 for a closed curve and 0 or ±1 for an open one whose ends lie off the slice. If n₋ - n₊ is large in the region, H therefore requires compensating positrons outside it. This conflicts with electron-dominated visible matter unless such positrons are unseen. The result does not remove that conflict and is conditional on H. The excluded fraction cannot be read off ordinary data with spectators, since connections between identical segments are generally unobservable. A clean observation satisfying the Corollary 2 premises would refute this formulation of H. I claim no such observation here. Virtual loops, as in vacuum polarization, lie outside the setting, so their measured effects are neither used nor explained.

## Where the hypothesis is used

It is used in step 1: the one line cannot contain a separate loop. If several components are allowed, steps 2 to 5 still count loops, but no pairing is excluded by connectivity, F is replaced by 1, and the events of Corollary 2 are allowed. The fact that the loop and the segment elsewhere must be on the same curve is exactly the one-electron claim.

## Extra inputs

- Real electrons and positrons in the region follow definite continuous world lines. Virtual lines are excluded (assumed, semiclassical regime).
- Electron lines turn only at e⁺e⁻ creations and annihilations. No beta decay, electron capture, muon decay or other process begins or ends an electron line in the region (assumed).
- Each creation starts one electron and one positron, and each annihilation ends one of each. Only finitely many events occur, at distinct points, and the world lines do not touch elsewhere (assumed).
- Every segment enters or is created once, and exits or is annihilated once. A particle that leaves does not re-enter (assumed).
- Every start lies in the chronological past of every end of the same species. This holds for example if creations and entries happen early and annihilations and exits happen later, in a region confined to a small box (assumed). Without it some pairings are impossible and the fraction can change. Corollary 2 does not need this input.
- At least one electron or positron segment exists outside the region (assumed, true in our universe).
- All pairings are counted equally. This defines the fraction and is not a dynamical law (assumed).
- Building permutations by inserting labels into cycles (standard). The permutation fact in step 4 is elementary combinatorics and no novelty is claimed for it. What I have not seen stated is the resulting KA/(N₋N₊) count for a one-electron history. No literature search was made.

## Weakest step

The weakest step is the physical reading of definite connections. For identical particles with overlapping wave packets, "which start joins which end" need not have a fact of the matter, and quantum amplitudes are not uniform over pairings. The derivation is exact for definite world lines in the stated regime. It gives no transition probability, and F is only an upper limit on the compatible fraction, because a loop-free pairing may still fail to join into one curve outside the region.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

I found no error or gap that affects the main claim or either corollary. The result is a derivation, conditional on H read as definite, semiclassical world lines.

**Full re-derivation and step check**

1. **Loop exclusion: correct.** A closed loop uses every segment end it touches. Segments meet only at creations and annihilations, so the loop is a complete connected component. A segment elsewhere is then a second component, which contradicts H. Open curves are covered too, because H puts any ends outside the region.

2. **Form of a loop: correct.** Following the orientation, the loop goes forward on an electron to an annihilation, backward on a positron to its creation, then forward on that creation's electron. Only positrons joining an inside creation to an inside annihilation can occur.

3. **Reduction to permutations: correct.**
   - With τ fixed, c_i and a_i share marked label i for i = 1,...,j. The other N₋ − j starts and ends are matched by arbitrary unmarked labels.
   - The map from σ to permutations of N₋ labels is a bijection.
   - A cycle of marked labels only is exactly a closed internal loop.
   - Any cycle through an unmarked label is not closed internally. Its true path meets a creation whose positron exits, an annihilation whose positron entered, an entry or an exit.

4. **Count: correct.**
   - The unmarked labels are inserted first. Each marked label then has s + 1 placements, one of which is a fixed point.
   - A marked-only cycle arises exactly when some marked label is inserted as a fixed point.
   - The product of s/(s+1) for s = N₋ − j to N₋ − 1 is (N₋ − j)/N₋.
   - I checked j = 0 (gives 1), j = 1 (a fixed point has probability 1/N₋) and j = N₋ (every permutation has a marked cycle, gives 0).
   - Corollary 1 follows, and it depends on τ only through j.

5. **Average over τ: correct.** The mean of j is KA/N₊. The excluded fraction is linear in j, so only the mean matters. The result is KA/(N₋N₊). Nothing outside the region is used, so F is correctly called an upper limit.

6. **Corollary 2: correct.** With no entries and no exits, N₋ = N₊ = K = A, so every label is marked and every pairing has a loop. This holds for any restricted set of allowed pairings, so the chronology input is not needed, as stated. With no entries, electron exits and positron exits both equal K − A, which must then be at least 1.

7. **Checks: correct.**
   - F is dimensionless. K, A ≤ N₋, N₊ gives 0 ≤ F ≤ 1.
   - K = A = n₋ = n₊ = 1 gives 1 excluded pairing of 4.
   - The case N₋ = 4, N₊ = 2, K = A = 2 gives F = 1/2 both ways.
   - The limits of no creations, no annihilations and many spectators are right.
   - Charge symmetry and flux balance hold: (N₋ − A) − (N₊ − A) = n₋ − n₊.

8. **Existing constraints: correct.**
   - I tested the step from n₋ − n₊ to a slice excess, since entries need not be simultaneous in general. Here all electron starts precede all electron ends, so a slice exists that crosses all N₋ electron segments. It crosses at most N₊ positron segments.
   - The excess in the region is therefore at least n₋ − n₊, and H requires compensating positrons outside it, up to ±1.
   - This needs the number of slice crossings to be well defined. The conflict with electron-dominated matter is stated, and no observation is claimed.

**Points tested that do not break the result**

- **Causal possibility.** Chronological ordering alone does not guarantee a connecting line that stays inside an oddly shaped, non-causally-convex region. The stated fraction is over all bijections, and excluded ones stay excluded. KA/(N₋N₊) and the bound F are therefore unaffected. The box example is convex.
- **Uniform counting.** It defines the fraction and is listed as an assumption. No probability is claimed.
- **Use of H.** H is used only in step 1 and is not strengthened beyond the declared kinematic formulation. Dropping connectedness removes the exclusion, as stated.
- **Triviality.** The physics input is simple and the permutation lemma is elementary, as the author says. The count over both species with entries and exits is still not a restatement of H.

**Extra assumptions, separate from H**

- Definite world lines, with no virtual lines.
- Turning only at e⁺e⁻ creations and annihilations.
- Finitely many distinct events, with no other contact between lines.
- No re-entry.
- The chronological condition on starts and ends.
- A segment elsewhere.
- Equal counting of pairings.

All are declared in the submission.

**Literature search**

I searched for:
- the one-electron universe with loop, pairing and permutation counting;
- single world line, disconnected loops and topology constraints;
- the marked-subset cycle probability.

I also checked the Wikipedia article through an automated page summary. I read the search results as summaries and did not read the papers in full. I found no KA/(N₋N₊) count and no equivalent bound. The qualitative point that closed loops would not be connected to the single electron line already appears in a forum comment. The search did not locate a source stating the (N − j)/N identity, but it is elementary and I verified it above.

Closest prior work:
- https://en.wikipedia.org/wiki/One-electron_universe (the hypothesis; the summary reported no counting of pairings)
- https://news.ycombinator.com/item?id=6446328 (the qualitative remark on closed loops)
- https://www.physicsforums.com/threads/the-one-electron-universe-suggested-by-wheeler.1085314/ (general discussion)
- https://arxiv.org/pdf/1211.7002, https://arxiv.org/pdf/1402.6158 and https://arxiv.org/pdf/1501.01606 (algebraic dynamics of many particles on one worldline; a different framework)
- https://arxiv.org/pdf/1507.04465 (permutations fixing a k-set; related combinatorics, a different event)

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Independent derivation.** Let a closed loop inside the region be a cyclic sequence: creation, electron, annihilation, positron traversed backward, creation, and so on. Such loops are the cycles of the partial map τ⁻¹σ that stay within the j creations c_i whose positrons end at annihilations inside.
- Matching labels on c_i and a_i, with any bijection of the remaining starts and ends, makes σ a uniform permutation of N₋ labels.
- The number of permutations of N in which every cycle meets a fixed set of size k is k·(N−1)!. With k = N₋−j, the loop-free fraction is (N₋−j)/N₋.
- For uniform τ, E[j] = KA/N₊.
- The excluded fraction is therefore KA/(N₋N₊), as claimed.

**Hypothesis.** H is a kinematic reading of "a single world line zigzags". The source describes one continuous path. Excluding ends inside the region is stated openly and is not what makes step 1 work. Uniform counting is declared as a definition of the fraction. I found no strengthening that carries the result.

**Step 1: holds.** World lines touch only at creations and annihilations, and all endpoints there are used up by the loop. A loop is therefore a full component. A segment outside the region cannot belong to it, so there are at least two components, contradicting H. The existence of that outside segment is listed as an input, and it is needed: without it, a single loop could be the whole history.

**Step 2: holds.** Following the curve from any event of a loop, every electron must end at an annihilation and every positron must run from an inside creation to an inside annihilation. Entries and exits cannot lie on an internal loop. The no-re-entry input removes paths that leave and return.

**Step 3: holds.** Relabeling is a bijection between the σ's and S_N₋. A path reaching an unmarked end goes either to an exit or to an annihilation whose positron entered through the boundary. Neither can close inside, so the arbitrary unmarked labels are harmless.

**Step 4: holds.** Insertion into cycle structure generates each permutation once, given the fixed order of marked labels. An all-marked cycle exists exactly when some marked label was inserted as a fixed point. The product of s/(s+1) over s = N₋−j,...,N₋−1 telescopes to (N₋−j)/N₋. At j = N₋ the s = 0 factor gives 0, which is correct because every cycle is then marked. At j = 0 the empty product gives 1.

**Step 5: holds.** It uses linearity of expectation. Each creation–annihilation positron link occurs in (N₊−1)! of the N₊! choices. Step 4 depends on τ only through j and is linear in j, so averaging is legitimate. "At most F" is the right quantifier, since a loop-free pairing may still fail to connect outside.

**Step 6: holds.** With no entries and no exits, N₋ = N₊ = K = A and the graph is a finite 2-regular graph, so every pairing contains a loop. This does not need the chronological-past input, as stated. With no entries, both exit numbers equal K−A, so both are at least 1.

**Step 7 checks, redone.**
- K=A=1, n₋=n₊=1: 1 of 4 pairings is excluded, matching 1/4.
- K=A=2, n₋=2, n₊=0: N₋=4, N₊=2, j=2 always. The fraction without a marked cycle is (2/3)(3/4) = 1/2, matching.
- K=A=1, n₋=1, n₊=0 (my own): N₋=2, N₊=1. One of two σ is excluded, and the formula gives 1/2.
- K=2, A=1, no entries (my own): N₋=N₊=2. A loop needs the same creation to supply both the electron and the positron to the annihilation, 2 of 4 pairings. The formula gives 2/4.
- K, A ≤ min(N₋,N₊), so 0 ≤ F ≤ 1. Charge symmetry and flux conservation are correct.

**Counterexample search.** I tried j = 0, j = N₋, no entries, A = 0, K > A, and only one species entering. None breaks the result.

**Non-fatal remarks.**
1. "Causally possible" is stated from chronological order in spacetime. For a region that is not causally convex (for example, disconnected), some causally possible joins could not stay inside the region. The pairings are defined as all bijections, so the stated count and the H exclusion are unaffected, and the confined-box example avoids the issue. Saying "causally convex region" would be cleaner.
2. In step 8, the 0 or ±1 slice count assumes a time slice that separates spacetime and a finite number of crossings. This is a standard side remark and is not used in the result.
3. The Corollary 2 "refutation" wording is properly conditional on the listed inputs.

**Searches and novelty.** I ran web searches, not an exhaustive literature review. I searched for the one-electron hypothesis combined with closed loops, pairing counts and permutation cycles; for the isolated-pair loop objection; and for the marked-cycle permutation identity.
- The qualitative point is already known in discussion: closed loops would not connect to the single line, and the graph would be disconnected. Search summaries attribute this to [Physics Forums](https://www.physicsforums.com/threads/the-one-electron-universe-suggested-by-wheeler.1085314/) and [Hacker News](https://news.ycombinator.com/item?id=6446328). I did not open those threads.
- The permutation identity k(N−1)!/N! is classical (from my own knowledge; the search returned no page stating it), and the author claims no novelty for it.
- I found no statement of the KA/(N₋N₊) count, Corollary 1, or the bounded-region form of Corollary 2.

Sources:
- [One-electron universe, Wikipedia](https://en.wikipedia.org/wiki/One-electron_universe) (fetched; summary mentions no pairing counts or isolated loops)
- [Physics Forums thread](https://www.physicsforums.com/threads/the-one-electron-universe-suggested-by-wheeler.1085314/) (search result only)
- [Hacker News discussion](https://news.ycombinator.com/item?id=6446328) (search result only)
