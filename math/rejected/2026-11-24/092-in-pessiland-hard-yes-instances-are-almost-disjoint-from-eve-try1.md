# In Pessiland, hard yes-instances are almost disjoint from everything samplable with a witness

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

I fix this formulation. PPT means probabilistic polynomial time, and algorithms receive 1^n.

**(P1) NP is hard on average.** There are a language L in NP, a polynomial-time samplable ensemble D = (D_n) and a constant c > 0 such that every PPT algorithm A satisfies Pr[A(1^n, x) ≠ L(x)] ≥ n^{-c} for infinitely many n. The probability is over x ~ D_n and A's coins.

**(P2) One-way functions do not exist, even infinitely often.** For every polynomial-time computable f, every polynomially bounded, polynomial-time computable length ℓ(n), and every constant b, there is a PPT algorithm J such that for all sufficiently large n, with z uniform in {0,1}^{ℓ(n)}, J(1^n, f(1^n, z)) outputs some z' in {0,1}^{ℓ(n)} with f(1^n, z') = f(1^n, z), with probability at least 1 - n^{-b}.

Having the inverter work for all large n, while hardness in (P1) is only required infinitely often, is a deliberate choice. It prevents the two halves from living on disjoint sets of lengths.

Let R be a polynomial-time witness relation for L, with witnesses of polynomially bounded length. A **time-n^k planted sampler** is a probabilistic machine G that on input 1^n halts within n^k steps and outputs a pair (x, w). Write G_n for its output distribution and G_n^1 for the distribution of x.

## Result

**Theorem.** Assume (P1) and (P2). For all positive integers k and d there are a PPT witness-finding algorithm S, a family of sets H_n ⊆ L, and an infinite set N of integers such that the following hold.

1. **H_n is where S fails.** H_n = {x in L : S(1^n, x) outputs a valid witness with probability less than 1/2}.
2. **The samplable distribution D hits H_n noticeably.** For all n in N, Pr_{x ~ D_n}[x in H_n] ≥ (1/2) n^{-c}. Here c is the constant of (P1), independent of k and d.
3. **No planted sampler hits it.** For every time-n^k planted sampler G and all sufficiently large n, Pr_{(x,w) ~ G_n}[(x,w) in R and x in H_n] ≤ n^{-d}.

Consequently:

4. **Near-maximal statistical distance.** Let G be a time-n^k planted sampler whose output lies outside R with probability at most ε(n). For all sufficiently large n in N, the total variation distance between G_n^1 and D_n conditioned on H_n is at least 1 - n^{-d} - ε(n).
5. **No polynomial domination.** Suppose e ≥ 0 and d > c + e. No time-n^k planted sampler G that always outputs pairs in R satisfies G_n^1(x) ≥ n^{-e} D_n(x) for all x in H_n, for infinitely many n in N.

One solver S and one family H_n, depending only on k and d, work against all time-n^k planted samplers at once.

## Why it matters

The informal slogan is that in Pessiland one cannot generate hard problems together with their solutions. The theorem gives a uniform, quantitative form. The hard yes-instances contain a noticeable D-mass on which the conditional distribution is nearly disjoint from every distribution generated with witnesses in time n^k, for any k fixed in advance. This holds even though D itself is sampled in one fixed polynomial time. In particular, no planted benchmark generator of that complexity can cover the hard core H_n of D, even with polynomial loss.

## Logic

Fix k and d.

1. **Universal planted function.** Let m(n) = ⌈log₂ n⌉ and ℓ(n) = m(n) + n^k. Read z in {0,1}^{ℓ(n)} as (i, r), with i an m(n)-bit integer and r a string of n^k coins. Define f(1^n, (i, r)) as follows. Run the i-th probabilistic machine on 1^n with coins r for at most n^k steps. If it halts with output (x, w) in R, output x (encoded as a valid value). Otherwise output ⊥. Simulation has polynomial overhead, so f is polynomial-time computable.

2. **Invert it.** Apply (P2) with b = d + 3 to get J, which fails to invert f with probability at most n^{-(d+3)} for all large n.

3. **The solver.** S(1^n, x) computes z' = J(1^n, x). If z' = (i', r') has the correct length, it reruns machine i' on 1^n with coins r' for n^k steps. If the output is (x, w') with (x, w') in R, it outputs w'. Otherwise it outputs "fail". S is PPT and never outputs an invalid witness. Whenever f(1^n, z') = x ≠ ⊥, S succeeds, by the definition of f.

4. **S solves every planted distribution.** Let G be a time-n^k planted sampler with index i. For n > i, the index i is representable in m(n) bits, and a uniform z has first part i with probability 2^{-m(n)} ≥ 1/(2n). Given first part i, the event f(1^n, z) ≠ ⊥ is exactly the event that G outputs a pair in R, and then f(1^n, z) is its instance x. Thus for all large n,
 Pr[G outputs (x,w) in R and S(1^n, x) fails] ≤ Pr[J fails | first part is i] ≤ 2n · n^{-(d+3)} = 2n^{-d-2} ≤ (1/2) n^{-d}.

5. **Item 3.** Define H_n as in item 1. S's coins are independent of G's. Given any x in H_n, S fails with probability greater than 1/2. Therefore
 (1/2) Pr[(x,w) in R and x in H_n] ≤ Pr[(x,w) in R and S(1^n, x) fails] ≤ (1/2) n^{-d}, which gives item 3.

6. **An amplified decision algorithm.** Let t(n) = ⌈(c+1) log₂ n⌉ + 1. Let A(1^n, x) run S independently t(n) times and answer 1 if some run finds a witness, and 0 otherwise. A is PPT and errs only when x is in L and all runs fail. By (P1), the set N₀ of all n with Pr[A(1^n, x) ≠ L(x)] ≥ n^{-c} is infinite.

7. **Item 2.** If x is in L \ H_n, each run succeeds with probability at least 1/2, so all runs fail with probability at most 2^{-t(n)} ≤ (1/2) n^{-(c+1)}. Hence for n in N₀,
 n^{-c} ≤ Pr[A errs] ≤ D_n(H_n) + (1/2) n^{-(c+1)} ≤ D_n(H_n) + (1/2) n^{-c}.
 So D_n(H_n) ≥ (1/2) n^{-c}. Take N = N₀. This proves items 1 to 3, and conditioning on H_n is well defined for n in N.

8. **Item 4.** Under D_n conditioned on H_n, the event H_n has probability 1. Under G_n^1 it has probability at most n^{-d} + ε(n) for large n, by item 3 plus the probability of an invalid output. Total variation distance is at least the difference of these probabilities.

9. **Item 5.** If the domination held at some n in N, then G_n^1(H_n) ≥ n^{-e} D_n(H_n) ≥ (1/2) n^{-(c+e)}. By item 3, for large n, G_n^1(H_n) ≤ n^{-d}, since G always outputs pairs in R. As d > c + e, we have n^{-d} < (1/2) n^{-(c+e)} for large n. So the domination fails for all large n in N. ∎

## Where the hypothesis is used

- The nonexistence of one-way functions (P2) is used in step 2, to obtain the single solver for all time-n^k planted samplers. Item 3 rests on it.
- Average-case hardness (P1) is used in step 6, applied to an algorithm built from that solver. Item 2 rests on it.
- Items 4 and 5 combine the two halves.

## Extra inputs

- Efficient universal simulation of probabilistic machines with polynomial overhead: standard.
- The existence of a polynomial-time witness relation for each NP language: standard (definition of NP).
- No other theorem or assumption is used. In particular, Yao's weak-to-strong amplification is not needed, because (P2) is stated directly with inversion error n^{-b} for every b.

## Weakest step

The most contestable point is the formulation, not a deduction. (P2) excludes infinitely-often one-way functions, and (P1) fixes one error exponent c for all algorithms. If (P2) only gave inverters for infinitely many n, the inverter's good lengths could miss the lengths in N, and the combination in items 4 and 5 would not follow. Also, S, H_n and N depend on k and d, so the theorem does not give a single set H_n that works against all polynomial-time planted samplers simultaneously.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

**Summary.** The deductions from (P1) and (P2) to items 1–5 are correct. I reject for two reasons. (P2) is stronger than the stated hypothesis, and the claims about "hard" instances in the title, "Why it matters" and "hard core" wording are not proved. The result is also close to a repackaging of a known argument.

**Fatal: the hypothesis is strengthened.**
- The hypothesis says "one-way functions do not exist". A standard one-way function must defeat every PPT inverter on all sufficiently large n. Negating this gives inverters that succeed noticeably only on infinitely many n. Even after Yao-type amplification, this gives inversion probability 1 - n^{-b} only at infinitely many lengths.
- (P2) demands an inverter that works for all large n, so it denies infinitely-often one-way functions too. This does not follow from the hypothesis. A world with infinitely-often one-way functions, no standard ones, and NP hard on average satisfies the hypothesis but violates (P2).
- The gap matters. Step 4 uses the all-n inverter to get item 3 "for all sufficiently large n". Items 4 and 5 then need item 3 on the infinite set N from (P1). With only infinitely-often inverters, the good lengths may miss N. The submission admits this under "Weakest step" ("the combination in items 4 and 5 would not follow"). Admitting it does not license an extra assumption.
- (P1) is also one reading among several: two-sided error, with one exponent c for all algorithms. If "hard on average" means distNP ⊄ AvgP or AvgBPP (errorless heuristics), then (P1) is a stronger assumption and no derivation is given. This is secondary to (P2).
- The fetched source page defines Pessiland informally, with no quantifiers. It does not support the infinitely-often reading.

**Serious: the headline is not what is proved.**
- H_n is defined as the set where one particular solver S fails. The theorem does not say H_n is hard for any other algorithm. Title phrases such as "hard yes-instances", and "hard core H_n", need a hardness statement for arbitrary PPT algorithms that is neither stated nor proved. H_n may contain, for example, easy instances that are merely not planted in time n^k.
- "Cannot cover the hard core, even with polynomial loss" overstates item 5. The exponent e must be fixed first with e < d - c, because H_n depends on d. No single H_n resists all polynomial losses. The same holds for "everything samplable" in the title, because k is fixed.

**Step-by-step check, with (P1) and (P2) granted.**
- **Step 1:** OK. The witness check and the clocked simulation are polynomial time. Any index i < n fits in m(n) bits.
- **Step 2:** OK, as a direct use of (P2). This is where the strengthening enters.
- **Step 3:** OK. If J returns a true preimage of x ≠ ⊥, the rerun outputs (x, w') in R.
- **Step 4:** OK. Conditioning costs a factor of at most 2n. The final bound 2n^{-d-2} ≤ (1/2)n^{-d} holds for n ≥ 2.
- **Step 5:** OK. S's coins are independent of G's, and its failure probability on H_n exceeds 1/2.
- **Steps 6–7:** OK. The arithmetic is correct. Minor point: c is an arbitrary real, so t(n) should use a computable (e.g. integer) upper bound on c, which is a trivial fix.
- **Step 8:** OK. The total variation bound follows from the event H_n.
- **Step 9:** OK for each fixed e < d - c.

**Triviality.** Once S solves every planted distribution (folklore: invert the instance-generating map, with a universal sampler), everything else is short bookkeeping. H_n is defined as S's failure set, item 2 says S does not solve (L, D), and items 4–5 evaluate one event. The source page already states the qualitative slogan: "We can easily create hard NP problems, but not hard NP problems where we know the solution." The new content is the quantitative packaging.

**What I searched.** I ran three web searches, on:
- Pessiland and instance-witness sampling
- one-way functions versus samplable solved instances, infinitely-often variants and universal inverters
- distance from planted distributions and domination

I also fetched the source blog page. I judged the papers below from search summaries and did not read them in full. I did not find the exact statement (items 2–5 with H_n and the total variation bound). The core, that no one-way functions means no hard solved instances, is known.

**Closest prior work:**
- Source blog, with the slogan: https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html
- Pass and Venkitasubramaniam, "Is it Easier to Prove Theorems that are Guaranteed to be True?": https://arxiv.org/pdf/1906.10837
- Hubáček, Naor and Yogev, "The Journey from NP to TFNP Hardness": https://eccc.weizmann.ac.il/report/2016/199/download/
- Wee, "Finding Pessiland": https://www2.seas.gwu.edu/~hoeteck/pubs/pessiland-tcc06.pdf
- Liu and Pass, "On One-way Functions and Sparse Languages": https://eprint.iacr.org/2021/890.pdf
- Hirahara, "Capturing One-Way Functions via NP-Hardness of Meta-Complexity": https://eccc.weizmann.ac.il/report/2023/037/download/
- Ilango, Ren and Santhanam, on samplable distributions and one-way functions: https://eccc.weizmann.ac.il/report/2021/082/download
- Work distinguishing infinitely-often from standard one-way functions, surfaced by search: https://eccc.weizmann.ac.il/report/2024/085/download and https://arxiv.org/pdf/2602.17651
