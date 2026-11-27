# At most one wing of a GHZ experiment can be nearly inert retrocausally

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed
The hidden state of a quantum system depends on the settings of measurements made on it in the future. The precise formulation fixed here is as follows.

- An n-qubit system (n ≥ 2) is prepared at a source. Wing i later receives setting x_i and gives outcome a_i = ±1. Write x = (x_1,...,x_n).
- The hidden state λ, fixed at the source before the settings are chosen, has distribution ρ(λ|x), which may depend on x.
- Because the settings are free inputs, dependence of ρ on x_i is read as influence of the later x_i on the earlier λ.

The retrocausal strength of wing i is

v_i = max (1/2) ∫ dλ |ρ(λ|x) − ρ(λ|x')|,

where the maximum is over all x, x' that differ only in entry i. Each setting is drawn from {Z, X, B_0, B_1}, with B_0 = (Z+X)/√2 and B_1 = (Z−X)/√2. Each v_i is a dimensionless number in [0,1], and v_i = 0 means that λ is statistically blind to x_i for these settings.

## Result
Assume the local response model of input E1 and exact quantum statistics for |GHZ_n> = (|0...0> + |1...1>)/√2.

**Main claim.** For every pair of wings i ≠ j,

v_i + v_j ≥ (√2 − 1)/2 > 0.207.

Hence at most one wing can have v_i < (√2 − 1)/4. At least n−1 wings must have v_i ≥ (√2 − 1)/4 > 0.103.

**Corollary 1 (the count is sharp).** Some model satisfying all the assumptions has exactly one wing with v = 0. So the number n−1 cannot be raised. Optimality of the constants is not claimed.

**Corollary 2 (the total is extensive).** Σ_i v_i ≥ n(√2 − 1)/4 > 0.103 n.

## Why it matters
Retrocausality restores local responses, but it cannot be confined to a few wings. In the GHZ setting above, adding a wing cannot add a second blind one: however large n is, all wings but at most one must influence the source state by at least a fixed amount independent of n. This rules out exact local models of GHZ_n, for n ≥ 3, in which one designated wing carries all the retrocausal influence. For n = 2 such one-wing models are allowed.

## Logic
1. **Model.** By the hypothesis and E1,

   P(a|x) = ∫ dλ ρ(λ|x) Π_k P_k(a_k|x_k,λ).

   Let m_k(x_k,λ) = Σ_a a P_k(a|x_k,λ), so |m_k| ≤ 1.

2. **Settings.** Fix a pair i, j. Every other wing measures X. Wing i measures A_0 = Z or A_1 = X. Wing j measures B_0 or B_1. Let (r,t) label the choice A_r, B_t, and let ρ_rt be the corresponding distribution of λ.

3. **Correlators.** Let s be the product of the outcomes of the other n−2 wings (s = 1 if n = 2). Define E_0t = <a_i a_j> and E_1t = <a_i a_j s>. Form

   S = E_00 + E_01 + E_10 − E_11.

4. **Quantum value.** For GHZ_n, <Z_i Z_j> = 1 and <X_1 X_2 ... X_n> = 1.
   - <Z_i X_j> = 0, because X_j flips one qubit. It maps |0...0> and |1...1> to states orthogonal to both of them, for n ≥ 3. For n = 2, Z_i X_j maps them to one-flip states, again orthogonal to both.
   - <X_i Z_j Π_{k≠i,j} X_k> = 0. The operator flips n−1 qubits, giving a state orthogonal to both branches when n ≥ 2.
   - Therefore E_00 = E_01 = E_10 = 1/√2 and E_11 = −1/√2, so S = 2√2.

5. **Hidden-state form.** With m_s(λ) = Π_{k≠i,j} m_k(X,λ), E_rt = ∫ dλ ρ_rt f_rt, where

   f_0t = m_i(A_0) m_j(B_t) and f_1t = m_s m_i(A_1) m_j(B_t).

   Since the other settings are fixed, m_s is the same function in all four runs. All |f_rt| ≤ 1.

6. **Pointwise bound.** For each λ,

   f_00 + f_01 + f_10 − f_11 = m_i(A_0)[m_j(B_0) + m_j(B_1)] + m_s m_i(A_1)[m_j(B_0) − m_j(B_1)].

   Its modulus is at most |m_j(B_0) + m_j(B_1)| + |m_j(B_0) − m_j(B_1)| ≤ 2.

7. **Price of changing the distribution.** If |f| ≤ 1, then |∫(ρ − ρ')f| ≤ ∫|ρ − ρ'| = 2D(ρ,ρ'), where D is total variation distance. Relative to ρ_00:
   - D(ρ_01,ρ_00) ≤ v_j
   - D(ρ_10,ρ_00) ≤ v_i
   - D(ρ_11,ρ_00) ≤ v_i + v_j, by the triangle inequality, changing one setting at a time.

8. **Combine.** Replacing every ρ_rt by ρ_00 in S costs at most 2v_j + 2v_i + 2(v_i + v_j). After the replacement, step 6 bounds the value by 2. Thus

   S ≤ 2 + 4(v_i + v_j).

   With S = 2√2 this gives v_i + v_j ≥ (√2 − 1)/2. The pair was arbitrary. Two wings both below half this bound would contradict it, which proves the main claim.

9. **Corollary 1.** Take λ = (x_1,...,x_{n−1}; a_1,...,a_{n−1}). Its setting entries equal the actual future settings of the first n−1 wings, and its outcome entries are drawn from the Born marginal. Wings 1 to n−1 output their recorded a_k. Wing n outputs a_n with the Born conditional probability P(a_n | x_n, λ).
   - The Born marginal of the first n−1 outcomes is independent of x_n by quantum no-signalling, so v_n = 0.
   - The responses are local in the sense of E1, and the product of marginal and conditional is the full Born distribution.
   - Here v_1 = ... = v_{n−1} = 1, so the main bound holds.

10. **Corollary 2.** Sum the main bound over all n(n−1)/2 pairs. Each v_i occurs n−1 times, so (n−1) Σ v_i ≥ [n(n−1)/2](√2 − 1)/2.

11. **Checks.**
    - Dimensions: S, probabilities and v_i are all dimensionless.
    - Blind limit: v_i = v_j = 0 gives S ≤ 2, the usual CHSH bound, as required.
    - Noisy limit: mixing GHZ_n with white noise at visibility V gives S = 2√2 V, so step 8 gives v_i + v_j ≥ (√2 V − 1)/2. This becomes trivial at V ≤ 1/√2, where this inequality is not violated.
    - Two-wing case: n = 2 requires only one influential wing, consistent with the explicit model in step 9.
    - Existing bounds: the lower bounds are below the maximum v_i = 1, and the model in step 9 reproduces all quantum statistics. The claim therefore conflicts with neither the Tsirelson bound nor no-signalling.

## Where the hypothesis is used
It enters in step 1, where ρ depends on the future settings, and in step 7, where that dependence supplies the only possible excess of S over 2. If the hypothesis is dropped while E1 to E3 are kept, ρ is fixed, S ≤ 2, and no model exists. If locality is dropped instead, the result fails: a model whose λ ignores all settings can reproduce GHZ statistics through nonlocal responses, with every v_i = 0. The result thus says where retrocausal dependence must reside once it is the mechanism that replaces nonlocal influence.

## Extra inputs
- **E1 (assumed): local factorized responses.** Given λ, outcomes are independent and wing k responds only to x_k. Every correlation between wings is carried by λ. Later randomness private to one wing is allowed and is absorbed into P_k.
- **E2 (assumed): free settings.** Settings are chosen independently, so dependence of ρ on x is interpreted as retrocausal. The inequality itself constrains any such dependence; only its causal reading needs E2.
- **E3 (standard): Born rule for GHZ_n.** Exact preparation, ideal projective measurements and no losses. The white-noise check replaces the state by V|GHZ_n><GHZ_n| + (1−V)I/2^n.
- **E4 (standard): triangle inequality** and the bound on expectation differences by total variation distance.
- **E5 (standard): quantum no-signalling,** used only in Corollary 1.

## Weakest step
The weakest step is E1 in step 1. A retrocausal theory could let λ fail to screen off the wings, for example by placing part of the correlation in variables outside the source state. Then v_i, as defined, need not carry the whole burden and the bound need not hold. A second limit is that v_i describes the uncontrolled hidden state. The derivation supplies no way to measure it directly, so the result constrains models and is not a laboratory test of retrocausality.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

I re-derived every step by hand, with no numerical check. This is a derivation conditional on the stated inputs, not a proof.

**Step findings**

1. **Model.** P(a|x) = ∫ρ(λ|x) Π P_k(a_k|x_k,λ) is the general factorized form once ρ may depend on x. All v_i are well defined for the finite setting set. Correct.

2. **Settings.** In all four runs the other n−2 wings stay at X, so only wings i and j change. Any retrocausal dependence on those other wings is constant across the four runs. This is the key point, and it is sound.

3. **Correlators.** E_0t = <Z_i B_t> has the other outcomes summed out. E_1t = <X_i B_t ΠX_k>. Both come from the same four setting contexts, as required.

4. **Quantum values.**
   - <ZZ> = 1 and <X...X> = 1.
   - <Z_i X_j> flips one qubit and gives 0.
   - <X_i Z_j ΠX> flips n−1 qubits, with 0 < n−1 < n, and gives 0 for all n ≥ 2.
   - So E_00 = E_01 = E_10 = 1/√2, E_11 = −1/√2 and S = 2√2. Correct for every n ≥ 2, including n = 2 with s = 1.

5. **Hidden-state form.** Factorization gives f_0t = m_i(Z)m_j(B_t) and f_1t = m_s m_i(X)m_j(B_t). Here m_s depends on λ only, because those settings are fixed. Correct.

6. **Pointwise bound.** |p+q| + |p−q| = 2max(|p|,|q|) ≤ 2. Correct. The factor m_s with |m_s| ≤ 1 does no harm.

7. **Distribution change.** |∫(ρ−ρ')f| ≤ 2D. The path 00→01→11 (or via 10) changes one entry at a time, so D(ρ_11,ρ_00) ≤ v_i + v_j. The maximum in v_i runs over all values of the other settings, so it covers these paths.

8. **Combination.** S ≤ 2 + 2v_j + 2v_i + 2(v_i+v_j) = 2 + 4(v_i+v_j). With S = 2√2, v_i + v_j ≥ (√2−1)/2 = 0.2071. Two wings both strictly below (√2−1)/4 = 0.10355 contradict this. Correct. The bound is not tight: the Friedman et al. bound S ≤ 2 + M_1 + M_2 + min(M_1,M_2), with M = 2v, is stronger. Optimality of the constants is explicitly disclaimed.

9. **Corollary 1.**
   - The Born marginal of wings 1..n−1 is independent of x_n, so v_n = 0.
   - Different x_k (k < n) give disjoint supports, so v_k = 1.
   - Wing n uses only x_n and λ. The undefined conditional at zero-probability λ has measure zero.
   - The full Born distribution is reproduced, so the count n−1 cannot be raised.

10. **Corollary 2.** (n−1)Σv ≥ [n(n−1)/2](√2−1)/2 gives Σv ≥ n(√2−1)/4. Correct.

11. **Checks.**
    - Dimensions are fine.
    - The blind limit gives S ≤ 2.
    - White noise has zero correlators, so S = 2√2 V and the threshold is V = 1/√2. Correct.
    - The Tsirelson bound and no-signalling are respected.

**Apparent conflict examined.** Hossain et al. (2107.12495) find that one party's dependence can suffice for a local model to reach the tripartite Mermin, Svetlichny or NS_2 quantum value. This does not contradict the submission. Their models match a particular inequality value, whereas the submission requires all the GHZ statistics for Z, X, B_0 and B_1. That forces the CHSH test on every pair, including pairs that exclude the dependent wing.

**Extra assumptions, separate from the hypothesis**
- Factorized local responses (E1).
- Settings exogenous (E2; only the causal reading needs it).
- Ideal GHZ Born statistics (E3).
- λ has a setting-conditional probability density and is located at the source. This sits inside the "precise formulation" and is really a modelling assumption. It is disclosed.
- Total variation is the chosen measure of influence.

**Use of the hypothesis.** It enters as the licence for ρ(λ|x). The inequality itself holds for any setting dependence of ρ, as E2 concedes. The line "if the hypothesis is dropped, ρ is fixed" means the hypothesis is negated. Under that reading it is correct. This is a wording point, not a gap.

**Triviality and novelty.**
- The bipartite core (steps 6–8) is standard Hall/Friedman measurement-dependence analysis. The conditional-CHSH treatment of GHZ is also known.
- What I did not find is their combination: a pairwise bound v_i + v_j for every pair, at most one nearly inert wing, the sharp n−1 count, and the extensive total.
- The advance is modest, but it is neither trivial nor a restatement of the hypothesis.

**Searched**
- Relaxed Bell inequalities and per-observer measurement dependence with GHZ/Mermin.
- Retrocausal n-party GHZ models with one-sided or all-but-one dependence.
- Hall's 2+M_1+M_2 bounds and n-partite generalizations.
- Number of free parties in measurement-dependent models.
- Pairwise conditional CHSH on GHZ with measurement dependence.
- Retrocausality bounds in total variation.

The arXiv PDFs were unreadable to the fetch tool, so I read HTML versions through its summaries. For 2608.00124 and 1809.01307 the summary covered only the first 100,000 characters. I did not open 1311.4678 or the MDPI paper, which I know only from search summaries.

**Closest prior work**
- https://arxiv.org/abs/2107.12495 : tripartite per-party measurement dependence for Mermin, Svetlichny and NS_2. It has no all-pairs theorem and no n-party count.
- https://arxiv.org/abs/2608.00124 : exact minimum global measurement dependence for n-party GHZ–Mermin. No per-party result appeared in the part read.
- https://arxiv.org/abs/1809.01307 : bipartite per-observer relaxed CHSH. It implies the two-party inequality, and more tightly.
- https://arxiv.org/abs/1311.4678 : conditional CHSH on pairs of multipartite states, with the other parties measuring X. No measurement dependence.
- https://arxiv.org/abs/2105.05721 : freedom of choice, with CHSH and Mermin compared.
- https://www.mdpi.com/1099-4300/20/6/478 : GHZ and retrocausality, qualitative.
- https://arxiv.org/abs/1002.0906 : source of the hypothesis.

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Independent route.** Projecting the other n−2 wings onto X outcomes with product s leaves wings i, j in (|00> + s|11>)/√2. Absorbing s into wing i's X outcome gives <ZZ> = 1, <XX>·s = 1 and zero cross terms. That is a maximal CHSH violation for every pair. A local model in which λ depends on neither setting of the pair cannot give S > 2, so at least one wing of each pair must be influential. A total-variation estimate makes this quantitative. This is the route the claim takes.

**Hypothesis.** ρ(λ|x) is a faithful formalization, and it is not strengthened. Locality (E1) and freedom of settings (E2) are stated separately. E1 is essential and is flagged as such. The maximum runs over a finite set of settings, so it exists, and 0 ≤ v_i ≤ 1.

**Steps**
1. The factorized model is correct under E1. |m_k| ≤ 1.
2. Choosing X for the other wings is allowed. ρ_rt differs from ρ_00 only through x_i and x_j.
3. Definitions are fine. E_0t does not use s, and marginalizing over the other wings is legitimate.
4. I rechecked this.
   - <Z_iZ_j> = 1 and <X…X> = 1.
   - Z_iX_j flips one qubit, so its expectation is 0 for n ≥ 2.
   - X_iZ_j∏X flips n−1 qubits. Since 1 ≤ n−1 ≤ n−1 < n, its expectation is 0.
   - E_00 = E_01 = E_10 = 1/√2 and E_11 = −1/√2, so S = 2√2.
5. Factorization gives f_rt as stated. m_s is the same function of λ in all four runs and |m_s| ≤ 1.
6. |u+w| + |u−w| = 2max(|u|,|w|) ≤ 2. Correct.
7. |∫(ρ−ρ')f| ≤ ∫|ρ−ρ'| = 2D. The path (00)→(10)→(11) changes one setting at a time, so D(ρ_11,ρ_00) ≤ v_i + v_j. Correct.
8. The cost is 2v_j + 2v_i + 2(v_i+v_j) = 4(v_i+v_j). Hence v_i+v_j ≥ (2√2−2)/4 = (√2−1)/2 = 0.20710… > 0.207, and half of that is 0.10355 > 0.103. Two wings strictly below half would contradict this, so "at most one" is right.
9. Model:
   - No-signalling makes the first n−1 outcomes independent of x_n, so v_n = 0.
   - Changing x_k for k < n gives disjoint supports, so v_k = 1.
   - λ contains x_1…x_{n−1}, so wing n's response depends only on (x_n, λ) and E1 holds.
   - Conditionals on zero-probability events are never needed.
   - The product is the exact Born distribution, so the count n−1 is sharp.
10. (n−1)Σv ≥ [n(n−1)/2](√2−1)/2 gives Σv ≥ n(√2−1)/4. Correct.
11. Checks:
    - White noise multiplies all four correlators by V, giving (√2V−1)/2, trivial for V ≤ 1/√2.
    - The blind limit S ≤ 2 is right.
    - n = 2 is consistent with the model.

**Side claims.** "One wing carrying all the influence is impossible for n ≥ 3" follows, because two other wings would have v = 0. It is correctly allowed for n = 2. The remark that dropping locality permits all v_i = 0 is correct.

**Counterexample search.** I looked for a one-wing model at n = 3. With λ depending only on x_1, wings 2 and 3 would have v = 0, which requires a local model of their CHSH correlations conditional on wing 1's X outcome. S = 2√2 forbids it. The literature reports that one-sided dependence reaches the tripartite Mermin and Svetlichny GHZ values (arXiv:2107.12495). This does not conflict. The claim needs Z together with X and B_t, not only the correlators in one such inequality. I found no counterexample.

**Prior work**
- The bipartite, per-observer relaxed CHSH bounds are known: Friedman et al., https://arxiv.org/abs/1809.01307. A search summary says its outlook suggests a GHZ extension; my fetch of the abstract page showed no GHZ treatment.
- Tripartite one- and two-sided relaxation: https://arxiv.org/abs/2107.12495 (read through the ar5iv version). It bounds individual inequalities and, as reported, has no per-pair trade-off or n−1 count.
- Exact global measurement dependence for n-party GHZ–Mermin: https://arxiv.org/html/2608.00124. It uses a global L1 measure. In the first 100,000 of 122,350 characters it does not address per-party dependence.
- Tripartite GHZ simulation: https://arxiv.org/abs/1310.8570. A search summary says it asks whether only some parties need give up independence. I could not read the PDF.
- Related, seen only in search summaries: Hall–Branciard https://arxiv.org/abs/2007.11903, Chaves et al. https://arxiv.org/abs/1411.4648, Blasiak https://arxiv.org/abs/2408.12740.
- Hypothesis source checked: https://arxiv.org/abs/1002.0906.

Searches covered relaxed Bell inequalities per observer, multipartite GHZ measurement dependence, all-but-one-party dependence, retrocausal GHZ models and subsets of parties giving up measurement independence. None gave the per-pair bound v_i + v_j ≥ (√2−1)/2 for GHZ_n or the sharp n−1 count. The ingredients are standard (relaxed CHSH plus steering of GHZ to Bell pairs), so the extension is modest. The search was not exhaustive.
