# Pessiland either flickers or has a hard core that no planted sampler can reach

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed

I use the weak, standard asymptotic reading of both halves. PPT means probabilistic polynomial time. A distributional NP problem (L, D) consists of L in NP and a polynomial-time samplable ensemble D = (D_n). Algorithms receive (1^n, x) with x ~ D_n, and err_n(A) = Pr[A(1^n, x) ≠ L(x)] over x and the coins of A.

**(P1) NP is hard on average.** DistNP is not contained in HeurBPP. That is, some (L, D) has no randomized heuristic scheme A(1^n, x, δ), running in time poly(n, 1/δ), with Pr_{x ~ D_n}[Pr[A(1^n, x, δ) ≠ L(x)] ≥ 1/4] ≤ δ for all n and δ.

**(P2) One-way functions do not exist (ordinary one-way functions, secure at all large lengths).** For every polynomial-time f there are a PPT A and a constant c such that, for **infinitely many** m, A inverts f on f(U_m) with probability at least m^{-c}.

(P2) does not exclude infinitely-often one-way functions (i.o.-OWFs). These are polynomial-time f such that for every PPT A and every c, A inverts f(U_m) with probability less than m^{-c} for infinitely many m.

## Result

A planted sampler for an NP relation R is a PPT G that on input 1^n outputs a pair (x, w). It is valid if its output always lies in R. Let G_n^1 be the distribution of x.

**Theorem.** In Pessiland, at least one of the following holds.

**(Core)** There are (L, D) in DistNP with witness relation R, a constant a, integers n_1 < n_2 < ..., and sets H_j ⊆ L such that:
1. D_{n_j}(H_j) ≥ (1/2) n_j^{-a} for every j.
2. For every PPT M and every q, for all large j and **every** x in H_j, Pr[M(1^{n_j}, x) outputs a witness for x] < n_j^{-q}.
3. For every planted sampler G and every q, for all large j, Pr[(x, w) ← G(1^{n_j}) satisfies (x, w) in R and x in H_j] ≤ n_j^{-q}.
4. Hence, for every valid planted sampler G and every q, the total variation distance between G^1_{n_j} and D_{n_j} conditioned on H_j is at least 1 - n_j^{-q} for all large j. Also, for every e, the domination G^1_{n_j}(x) ≥ n_j^{-e} D_{n_j}(x) for all x in H_j fails for all large j.

**(Flicker)** i.o.-OWFs exist, and for every (L, D) in DistNP and all positive integers k, a there is a PPT A such that for infinitely many N, err_n(A) < n^{-a} **for every n in [N, N^k]**.

One sequence of sets H_j works against all PPT solvers, all planted samplers and all polynomial bounds simultaneously.

## Why it matters

The slogan "in Pessiland one cannot generate hard problems with their solutions" is problematic under the standard definitions, because average-case hardness and inversion may occur at different input lengths. The theorem determines what survives. Either the slogan holds in a strong form, with a noticeable part of D that is hard instance by instance and nearly invisible to every planted generator, or Pessiland is degenerate. In the degenerate case every DistNP problem becomes easy on average throughout arbitrarily long polynomial ranges of lengths, infinitely often, and infinitely-often cryptography exists.

In particular, if some DistNP problem is hard at some length in every window [N, N^k] with N large, for one fixed k and one fixed polynomial error bound, then Core holds.

## Logic

**1. Normal form of (P1).** There are (L, D) in DistNP and a positive integer a such that every PPT A has err_n(A) ≥ n^{-a} for infinitely many n. To see this, take (L_0, D_0) from (P1) and let ⟨n, m⟩ be the Cantor pairing, so ⟨n, m⟩ ≥ m. Put L = {(1^n, 1^m, x) : x in L_0}, and let D at index ⟨n, m⟩ output (1^n, 1^m, x) with x ~ (D_0)_n. If some PPT A had error less than 1/⟨n, m⟩ ≤ 1/m at all but finitely many indices, then take m = ⌈4/δ⌉. By Markov's inequality, the x on which A errs with probability at least 1/4 have mass at most 4/m ≤ δ. Hardwire the finitely many exceptional indices: each involves finitely many inputs. This gives a heuristic scheme for (L_0, D_0), a contradiction. So a = 1 works.

**2. Lemma (inversion with small failure).** Let f be polynomial-time and b a constant. (i) By (P2), some PPT J inverts f(U_m) with failure probability at most m^{-b} for infinitely many m. (ii) If no i.o.-OWF exists, some PPT J does so for all large m.

Proof. Assume b is a positive integer. Yao's direct product F(z_1, ..., z_t) = (f(z_1), ..., f(z_t)), with t = m^{b+1} and |z_i| = m, has this length-by-length property: an inverter with probability at least 1/poly(m) for F at parameter m yields an inverter for f at length m with failure at most m^{-b}, for all sufficiently large m. Extend F to inputs of every length s by using the largest m = m(s) with m·t(m) ≤ s and ignoring the remaining bits. Then s and m(s) are polynomially related and m(s) → ∞. Apply (P2), respectively the nonexistence of i.o.-OWFs, to F. The inverter for f at length m tries every s with m(s) = m. There are polynomially many, and each candidate is checked by evaluating f. ∎

**3. Universal window function.** Fix R and integers j, k ≥ 1. Let u = ⌈log₂ N⌉ and ℓ(N) = (ku + 1) + u + N^{kj} for N ≥ 2, which is strictly increasing. On an input z of length s ≥ ℓ(2), let N be the largest integer with ℓ(N) ≤ s. Read z as (n, i, r) plus ignored bits, with n in ku + 1 bits, i - 1 in u bits, and r of N^{kj} bits. If N ≤ n ≤ N^k, run the i-th probabilistic machine on 1^n with coins r for at most n^j steps. If it outputs (x, w) in R, output (1^n, x). In all other cases, including shorter z, output ⊥. This f_{j,k} is polynomial-time.

**4. Solver.** Apply step 2 to f_{j,k} with b = kj + k + 2 to get J. Let S_{j,k}(1^n, x) do the following for every N ≥ 2 with N ≤ n ≤ N^k and every s with ℓ(N) ≤ s < ℓ(N+1). Compute z' = J(1^s, (1^n, x)). If z' has length s, rerun the machine it specifies and output any w' found with (x, w') in R. If no w' is found, output "fail". There are polynomially many pairs (N, s), so S_{j,k} is PPT. It never outputs a false witness, and it succeeds whenever one J call returns a true preimage.

Call N good if some such s has J failure at most s^{-b}. Since s ≥ ℓ(N) ≥ N, this failure is at most N^{-b}. By step 2(i) infinitely many N are good. If no i.o.-OWF exists, all large N are good.

**5. Guarantee.** Let N be good and N ≥ 2^{k+3}. For all n in [N, N^k] and 1 ≤ i ≤ N, a uniform z has this (n, i) with probability at least 1/(2(2N)^{k+1}). Conditioned on this, f outputs (1^n, x) exactly when machine i, clocked at n^j, outputs (x, w) in R. Hence
Pr[machine i on 1^n, clocked at n^j, outputs (x, w) in R and S_{j,k}(1^n, x) fails] ≤ 2(2N)^{k+1} N^{-kj-k-2} = 2^{k+2} N^{-1} N^{-kj} ≤ (1/2) N^{-kj} ≤ (1/2) n^{-j}.

**6. Case split.** Suppose Flicker fails. Then one of these holds.

- (A) There are no i.o.-OWFs. Take (L, D) and a from step 1 and k = 1.
- (B) Some (L, D), k, a satisfy: for every PPT A and all large N there is n in [N, N^k] with err_n(A) ≥ n^{-a}.

In both cases the following holds.

(*) For every j and every PPT A there are arbitrarily large good N (for f_{j,k}) and some n in [N, N^k] with err_n(A) ≥ n^{-a}.

In case (A), all large N are good, and one takes N = n for any of the infinitely many n with err_n(A) ≥ n^{-a}. In case (B), take any large good N.

**7. Diagonal construction.** Fix a witness relation R for L. Let M_1, M_2, ... enumerate all clocked probabilistic polynomial-time machines, so that every PPT algorithm appears. Let B_j(1^n, x) run S_{j,k}, M_1, ..., M_j, check each output with R, and output a valid witness if one is found. For each fixed j, B_j is PPT. Let A_j repeat B_j independently ⌈(a+1) log₂ n⌉ + 1 times and answer 1 exactly when a witness is found. By (*), choose a good N_j ≥ max(j, 2^{k+3}), larger than n_{j-1}, and n_j in [N_j, N_j^k] with err_{n_j}(A_j) ≥ n_j^{-a}. Define
H_j = {x in L : B_j(1^{n_j}, x) finds a witness with probability less than 1/2}.

**8. Item 1.** A_j errs only on x in L. On x in L \ H_j it errs with probability at most (1/2) n_j^{-(a+1)}. So n_j^{-a} ≤ D_{n_j}(H_j) + (1/2) n_j^{-a}.

**9. Item 2.** Given M and a positive integer q, let M' run M 2n^q times and output a valid witness if one appears. M' is some M_i. For j ≥ i and x in H_j, M' succeeds with probability less than 1/2. If M succeeded with probability at least n_j^{-q}, then M' would succeed with probability at least 1 - e^{-2} > 1/2, a contradiction.

**10. Item 3.** Let G be machine i with running time at most n^e for n ≥ 2, and let j ≥ max(i, e, q). Then i ≤ j ≤ N_j and the clock n_j^j does not interrupt G. For every x in H_j, S_{j,k} fails with probability greater than 1/2, using coins independent of G. By step 5,
(1/2) Pr[(x, w) in R, x in H_j] ≤ (1/2) n_j^{-j} ≤ (1/2) n_j^{-q}.

**11. Item 4.** The event H_j has probability 1 under D_{n_j} conditioned on H_j, and probability at most n_j^{-q} under G^1_{n_j}. This gives the distance bound. If the domination held at j, summing over H_j would give G^1_{n_j}(H_j) ≥ (1/2) n_j^{-(a+e)}, contradicting item 3 with q = a + e + 1 once n_j > 2. So Core holds whenever Flicker fails. ∎

## Where the hypothesis is used

- (P2) is used in step 2(i), which supplies infinitely many good N. Without it, case (B) has no solver and item 3 has no proof.
- (P1) is used in step 1, and through it in case (A). Without (P1), the conclusion itself can fail: if DistNP were contained in HeurBPP, then i.o.-OWFs would not exist, so Flicker would fail, and Core would fail as well because items 1 and 2 imply average-case search hardness.
- Core combines both at the same lengths n_j: item 1 is hardness, item 3 is invertibility.

## Extra inputs

- Yao's weak-to-strong amplification of one-way functions, in its length-by-length form: standard. Its proof is a reduction at each length separately, so it applies to infinitely many lengths and to all large lengths. The padding is handled in step 2.
- Efficient clocked universal simulation, and the existence of polynomial-time witness relations for NP languages: standard.
- For the remark that Core and Flicker both fail if DistNP is contained in HeurBPP (not used in the proof): the search-to-decision reduction for DistNP of Ben-David, Chor, Goldreich and Luby: standard.
- Nothing else is assumed.

## Weakest step

The result is a disjunction, and I do not show that Flicker is impossible. With (P2) excluding only ordinary one-way functions, good lengths and hard lengths may be far apart, so some such alternative cannot be avoided by this argument. The formulation also takes "hard on average" in the two-sided-error sense (DistNP not in HeurBPP). Hardness only against errorless algorithms would not suffice for step 1. The step needing most care is (*) in step 6, where hardness and inversion are placed at the same length. It relies on step 5 controlling a whole window [N, N^k] with one function f_{j,k}.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Step-by-step check**

- **Hypothesis reading.** (P1) is two-sided average-case hardness (DistNP ⊄ HeurBPP). (P2) is the negation of "OWFs secure at all large lengths". The cited blog post says only "NP problems hard on average but no one-way functions exist", and both choices are accepted formalizations.
  - The phrase "weak, standard reading" is generous for P1. Errorless hardness (DistNP ⊄ AvgBPP) is formally weaker, and the submission admits it would not suffice. I count this as a disclosed choice of definition, not an added assumption, though it does narrow the headline claim.

- **Step 1: correct.** Index ⟨n,m⟩ ≥ max(n,m), so the new ensemble is samplable. Markov gives mass at most 4/m ≤ δ. The exceptional indices involve finitely many inputs, since each sampler has finite support. The conclusion with a = 1 follows.

- **Step 2: correct.** I rederived Yao length by length.
  - With F-inversion probability ε = 1/poly and threshold ε/(2t), the good set G satisfies μ(G)^t ≥ ε/2. Hence 1−μ(G) ≤ ln(2/ε)/t = O(log m)/m^{b+1}. Adding the repetition error gives at most m^{-b} for large m.
  - The infinite set of lengths is preserved, because each m has finitely many s with m(s) = m, and m(s) → ∞.
  - Presentation point: a preimage under padded F could have a different length. Since t(m) = m^{b+1} is injective, a t-tuple determines m, so the components still have length m. J can also check length directly. This is harmless.

- **Step 3: correct.** n ≤ N^k ≤ 2^{ku} fits in ku+1 bits, and i−1 < N ≤ 2^u fits in u bits. n^j ≤ N^{kj} means there are enough coins. f is polynomial time because s ≥ N^{kj}.

- **Step 4: correct.** Infinitely many s give infinitely many good N, since each N owns finitely many s. Any same-length preimage of (1^n,x) encodes a run that produces a genuine witness for x. Failure of S therefore implies failure of J at the good s.

- **Step 5: correct.** 2^{-(ku+1)-u} ≥ 1/(2(2N)^{k+1}) because 2^u ≤ 2N. The exponent k+1−(kj+k+2) equals −kj−1. N ≥ 2^{k+3} gives the factor 1/2, and N^{-kj} ≤ n^{-j} for n ≤ N^k.

- **Step 6: correct.** The negation of Flicker is exactly (A) or (B), with quantifiers in the right order. In (A), k = 1 and the window is {N}, so eventual goodness and infinitely-often hardness coincide. In (B), hardness in all late windows meets infinitely-often goodness. (P2) is redundant in (A), since absence of i.o.-OWFs implies it, and it is needed in (B).

- **Steps 7–8: correct.** There is no circularity: A_j and f_{j,k} are fixed before N_j and n_j are chosen, and (*) is applied separately for each j. A_j never errs outside L. Off H_j its error is at most (1/2)n_j^{-(a+1)}, which gives D(H_j) ≥ (1/2)n_j^{-a}.

- **Step 9: correct.** M' is a fixed PPT machine, hence some M_i. B_j includes it for j ≥ i. The bound 1−e^{-2} > 1/2 gives the contradiction for every x in H_j.

- **Step 10: correct.** On H_j, B_j succeeds with probability below 1/2. So S_{j,k} fails with probability above 1/2, independently of G's coins. The clock n^j covers G for j ≥ e, and i ≤ j ≤ N_j.

- **Step 11: correct.** (1/2)n^{-(a+e)} > n^{-(a+e+1)} for n > 2. Validity of G is used where needed.

- **Remark on removing (P1): correct.** HeurBPP easiness plus the Ben-David–Chor–Goldreich–Luby search-to-decision reduction gives a witness finder at all lengths. This contradicts items 1 and 2. It also inverts all polynomial-time functions at all large lengths, so i.o.-OWFs do not exist.

- **Triviality.** The underlying idea is folklore: without OWFs, sampled instance–witness pairs can be solved. The contribution is putting hardness and inversion at the same lengths, through one function covering a whole window, together with a single diagonal H_j and an explicit degenerate alternative. The depth is modest, but this is neither vacuous nor a restatement. The result is a disjunction and the submission says so.

**Novelty search**

I ran searches on:
- Pessiland with infinitely-often OWFs, planted samplers and input lengths
- hard-core sets far from solved-instance samplers
- the infinitely-often versus almost-everywhere gap
- Pass–Venkitasubramaniam

I found no statement of this Core/Flicker dichotomy. Limits: the Hirahara–Nanashima and Pass–Venkitasubramaniam PDFs did not decode. I know those two only from search snippets and bibliographic data, so I cannot rule out an overlapping lemma. The others I know from snippets, plus the abstract page for Quantum Pessiland.

Closest prior work:
- Hirahara–Nanashima, "A Sharp Characterization of Pessiland": https://eccc.weizmann.ac.il/report/2026/052/download/
- Pass–Venkitasubramaniam, "Is it Easier to Prove Theorems that are Guaranteed to be True?": https://arxiv.org/pdf/1906.10837
- Livne, which states that a hard-on-average sampler of instance–solution pairs implies OWFs: https://eccc.weizmann.ac.il/report/2009/143/download
- Wee, TCC 2006, an oracle Pessiland: https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf
- Bogdanov–Trevisan survey, "Average-Case Complexity": https://arxiv.org/pdf/cs/0606037
- Brzuska–Couteau, fine-grained OWFs from strong average-case hardness: https://eprint.iacr.org/2020/1326.pdf
- "Fine-Grained Complexity in a World without Cryptography": https://eprint.iacr.org/2025/324
- "Quantum Pessiland": https://arxiv.org/abs/2608.29493v1
- Hypothesis source: https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Hypothesis reading**
- The blog source says only "NP problems hard on average but no one-way functions exist".
- (P2) denies only ordinary OWFs. Its inverter works at infinitely many lengths, which is the weak reading and is not strengthened.
- (P1), DistNP ⊄ HeurBPP, is a standard meaning of "hard on average". It is formally stronger than DistNP ⊄ AvgBPP (errorless), and the text says so under "Weakest step". I do not count it as a strengthening of the informal hypothesis. The theorem is not claimed for the errorless reading.

**Independent route**
1. Put all short machines and all n in a polynomial window into one function.
2. Amplify that function so it inverts with failure at most m^{-b}.
3. Conclude that the inverter solves every planted instance up to small error.
4. Diagonalize against this solver together with M_1, ..., M_j at a length that is both hard and good.

The claimed proof follows this route.

**Step 1: holds**
- Cantor pairing is a bijection, so each index carries one pair (n, m).
- If err < 1/⟨n,m⟩ ≤ 1/m ≤ δ/4, Markov gives bad mass at most 4/m ≤ δ.
- The exceptional indices are finitely many with finite supports, so hardwiring is legitimate. Hence a = 1 works.

**Step 2: holds**
- Yao's amplification with t = m·m^b is the standard parameter choice, and the reduction is length by length. The good-set bound is about (1 − 1/(2m^b))^{m^{b+1}} ≤ e^{-m/2}.
- Padding is correct. m(s) and s are polynomially related, and each m has only polynomially many s. Infinitely many good s therefore give infinitely many good m, and "all large" carries over too.
- Tuples for different m have different numbers of components, so a preimage of F decodes to blocks of length m. This makes J's outputs have length s in step 4, as that step needs.
- The negation of i.o.-OWF is "some A and c succeed at all large m", which is what (ii) uses.

**Step 3: holds**
- N^k ≤ 2^{ku} fits in ku+1 bits, i−1 < N ≤ 2^u fits in u bits, and n^j ≤ N^{kj} ≤ s.
- ℓ is strictly increasing, and f_{j,k} is polynomial-time.

**Step 4: holds**
- There are polynomially many pairs (N, s). Outputs are checked with R, and a true preimage of (1^n, x) yields a witness.
- Each N has finitely many s, so infinitely many good s give infinitely many good N. Also s ≥ N.

**Step 5: holds**
- 2^{ku+1+u} < 2(2N)^{k+1}.
- The bound is 2(2N)^{k+1} N^{-kj-k-2} = 2^{k+2} N^{-1} N^{-kj} ≤ ½N^{-kj} ≤ ½n^{-j} for N ≥ 2^{k+3} and n ≤ N^k.
- ⊥ outputs only help, and J's coins are fresh.

**Step 6: holds**
- The negation of Flicker is (no i.o.-OWF) or (some (L,D), k, a such that for every A and all large N some n in [N, N^k] has err ≥ n^{-a}). These are cases A and B.
- (*) follows in both. In A, all large N are good and N = n. In B, hardness holds in every large window, so any of the infinitely many good N works.

**Steps 7–8: hold**
- For fixed j, B_j and A_j are PPT. N_j and n_j are then chosen, so no uniformity in j is needed.
- A_j errs only on L. Off H_j the error is at most 2^{-t} ≤ ½n^{-(a+1)}. Hence D(H_j) ≥ ½n^{-a}.

**Step 9: holds**
- Amplified success is at least 1 − e^{-2} > ½, which contradicts the definition of H_j. This covers every x in H_j. Non-integer q can be rounded up.

**Step 10: holds**
- i ≤ j ≤ N_j, and the clock n^j ≥ n^e does not interrupt G. S is one component of B_j, so it fails with probability > ½ on each x in H_j.
- S's coins are independent of G, so ½·Pr ≤ ½n^{-j}. Validity of G is not needed here.

**Step 11: holds**
- The total variation bound is immediate.
- Domination would give G^1(H_j) ≥ ½n^{-(a+e)} > n^{-(a+e+1)} for n > 2, a contradiction.
- The order of quantifiers (one sequence H_j for all M, G, q) is respected.

**Side remarks**
- The "in particular" corollary is exactly case B.
- If DistNP ⊆ HeurBPP, then i.o.-OWFs do not exist (Bogdanov–Trevisan Thm 27, inversion at every n). Randomized heuristic search also exists (Thm 26, stated for (NP,U); the samplable case is covered because DistNP ⊆ HeurBPP is assumed for all samplable D). So Flicker and Core both fail, as claimed. The proof does not use this remark.

**Counterexample search**
- I tested k = 1 windows, small N, ⊥ outputs, x outside supp(D), invalid samplers, non-integer exponents, and preimages of the wrong length. None breaks the argument.
- The theorem does not claim to exclude Flicker.

**Novelty search**
- I searched for Pessiland combined with planted or solved-instance samplers, hard cores, i.o.-OWFs and length gaps. I read search results and abstracts, not full papers.
- The nearest items found are different statements. The ingredients (Yao amplification, universal functions, the equivalence between generating solved hard instances and OWFs) are standard, so the theorem is close to folklore in spirit. I found no published statement of this dichotomy.

Sources:
- [Blog post with the hypothesis](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
- [Bogdanov–Trevisan, Average-Case Complexity](https://ar5iv.labs.arxiv.org/html/cs/0606037) (checked Thms 26 and 27 through an automated page excerpt)
- [Impagliazzo 1995](https://www.cs.columbia.edu/~tal/3261/Impagliazzo5worlds.pdf) (search result only)
- [Wee, Finding Pessiland](https://www2.seas.gwu.edu/~hoeteck/pubs/pessiland-tcc06.pdf) (search result only)
- [Pass–Venkitasubramaniam](https://arxiv.org/pdf/1906.10837) (search result only)
- [Hirahara–Nanashima, A Sharp Characterization of Pessiland](https://eccc.weizmann.ac.il/report/2026/052/) (abstract summary only)
- [Learning in Pessiland](https://eccc.weizmann.ac.il/report/2023/100/) (search result only)
- [Moran et al., No iO in Pessiland](https://eprint.iacr.org/2013/643) (search result only)
