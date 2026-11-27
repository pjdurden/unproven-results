# The price of a law: sub-binomial answers when probability is nothing but the finished record

- Hypothesis: #84 It from bit ([file](../../hypotheses/084-it-from-bit.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

"It from bit" is ambiguous, so I fix one formulation. Take a class of repeatable yes/no questions (same question, same preparation).

- **H1 (finite bits).** All physical content about the class is a list of N registered yes/no answers x_1, ..., x_N, with N finite.
- **H2 (no law behind the answers).** A physical probability is a physical quantity, so it too exists only through the answers. The law p of the class is the fraction of yes answers in the complete list: p = K/N, with K = Σ x_i. No separate chance parameter generates K.
- **H3 (no fact behind the labels).** Nothing beyond the answers distinguishes one act in the class from another. Given the law, all lists with that law have equal weight.

This replaces my earlier result, whose parameter-count and per-event bit claims were wrong.

## Result

Write q = 1 − p, with 0 < p < 1. In standard quantum theory, answers given the law are independent with chance p. Under H1 to H3 they are not.

**(a) Correlation.** For any two distinct acts in the class,

Cov(x_i, x_j | p) = −pq/(N − 1).  (1)

**(b) Self-restoring law.** If k of the n answers so far are yes (n < N),

P(next is yes | k, n, p) = p − (k − np)/(N − n).  (2)

**(c) Sub-binomial fluctuations.**

Var(k | p) = npq (N − n)/(N − 1).  (3)

**(d) Price of a law.** Relative to independent answers with the same p, the complete list has an entropy deficit

Δ = −log2[ C(N,K) p^K q^(N−K) ] = ½ log2(2πNpq) + O(1/(Npq)) bits.  (4)

**(e) Detectability.** If fraction f = n/N of the class has been answered, with f fixed in (0,1) and N large, the relative entropy of the observed answers to the independent model tends to

D(f) = −½[f + ln(1 − f)] nats, with D(f) = f²/4 + O(f³).  (5)

This limit does not depend on p.

## Why it matters

The result is a parameter-sharp departure from independent trials, fixed by one integer N. Fluctuations about a lawful value are too small by the factor 1 − f. For r unrelated classes with the same f, the expected log-likelihood ratio is r D(f), so a test needs roughly r ≳ 4/f² classes (small f).

Comparing blocks within one sample cannot reveal the effect usefully. For two disjoint blocks of size b, Var(k_1 − k_2) = 2bpq N/(N − 1), differing from the independent value only at order 1/N. The order-f signal appears only relative to a law value known independently of the sample.

## Logic

1. By H2, conditioning on the law p means conditioning on K = Np. By H3, each of the C(N,K) lists has weight 1/C(N,K).

2. A particular string of n answers with k yes has C(N−n, K−k) completions, so its probability is C(N−n, K−k)/C(N,K). Thus k is hypergeometric.

3. By symmetry E[x_i] = K/N = p, so Var(x_i) = pq. Since Σ x_i = K is fixed, 0 = Var(Σ x_i) = Npq + N(N − 1)c, where c is the common covariance. This gives (1).

4. Var(k) = npq + n(n − 1)c = npq[1 − (n − 1)/(N − 1)], which is (3). The block formula in the previous section is 2b(pq − c), which follows from the same c.

5. After n answers, N − n remain, of which K − k are yes, all arrangements being equally weighted. Hence P(next is yes) = (K − k)/(N − n). Substituting K = pN = p(N − n) + pn gives (2).

6. Each allowed list has probability 1/C(N,K) under H and p^K q^(N−K) in the independent model. The relative entropy is therefore exactly −log2[C(N,K) p^K q^(N−K)]. Every allowed list has the same independent-model probability, with −log2 equal to N h(p), where h is the binary entropy. So this is also N h(p) − log2 C(N,K), an entropy deficit. Stirling's formula gives (4).

7. Given k, both models are uniform over the orderings of n answers. So the relative entropy of the observed strings equals that of the counts. For fixed f and large N, the two count distributions have the same mean np and tend, after scaling, to Gaussians with variance ratio v = 1 − f. Stirling's formula gives the pointwise log ratio in the central region, and the tails contribute negligibly. The Gaussian relative entropy is ½(v − 1 − ln v), which is (5).

**Checks**

- *Dimensions.* N, K, n, k, p and f are pure numbers. Δ is in bits and D in nats.
- *Limit N → ∞, n fixed.* Equations (1) to (3) reduce to independent trials.
- *Limit n = N.* Var(k) = 0, as the complete record is the law. Equation (5) diverges logarithmically as f → 1, where it ceases to apply; the exact finite value is (4).
- *Exact small case.* For N = 4, K = 2: Δ = −log2(6/16) = 1.415 bits; the leading formula gives ½ log2(2π) = 1.326. After one yes, (2) gives ½ − (½)/3 = 1/3, agreeing with direct counting (one yes left among three).
- *No signaling.* Before any outcome is known, every answer has marginal p, however many other answers are sought elsewhere. With N fixed, a distant choice to ask does not change local statistics. Distant outcomes are correlated with local ones, but outcomes are not controllable.
- *Existing bounds.* Suppose a class with independently known p yields z = (k − np)/√(npq) with |z| = 1. Under H, z is approximately Gaussian with variance 1 − f. A two-sided 95% test rejects f when 1/√(1 − f) > 1.96, that is f > 0.74, so N > 1.35 n. This uses a hypothetical value; I analyzed no dataset. Ordinary binomial behavior requires only that N well exceed the tested n. Since the result has no lower limit on f, it conflicts with no such data.

## Where the hypothesis is used

- **H1** supplies a finite N. With N infinite, all effects vanish.
- **H2** is decisive. If a chance p stood behind the list, K would be binomially distributed, and averaging step 1 over that distribution would restore exactly independent trials. Denying the hidden p is what removes that average and yields (1) to (5).
- **H3** turns the fixed K into equal weights.

Standard quantum theory, with the Born probability as a parameter prior to outcomes, gives c = 0.

## Extra inputs

- Hypergeometric counting, Stirling's formula, Gaussian limit and relative entropy: **standard**.
- Equal weighting of lists (H3), part of my formulation and not stated in the source claim: **assumed**.
- The class is well defined, and N is fixed independently of observers' choices: **assumed**.
- p is the exact full-record value, with Np an integer; a theoretical irrational value can hold only to within rounding of order 1/N: **assumed**.
- For tests: p is known independently of the sample (for example, by a symmetry that the complete record obeys exactly), systematic bias is small compared with √(pq/n) and not dependent on time, and different classes are unrelated: **assumed**.
- Large N at fixed f, and p away from 0 and 1: **assumed**, for (5). Large Npq: **assumed**, for the asymptotic form in (4).

## Weakest step

The weakest step is the physical identification in H2 of the law with the exact frequency in the complete record, together with the choice of reference class. The hypothesis does not say which acts count as "the same question", and N, hence f, depends on that choice. If every similar event in cosmic history belongs to one class, f is negligible and the effect is unobservable in practice. A reader could also accept that all content is answers while holding that a law is only approximately their frequency. Spread in K of order √(Npq) around the theoretical value would erase the effect. Given H1 to H3 the remaining argument is exact counting, except for the asymptotic forms in (4) and (5). Finite-population sampling formulas are textbook material. I have not seen them derived as a consequence of "it from bit", but I made no literature search.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: KNOWN
NOTES:

I found no algebra errors in (1)–(5). The submission fails on its physics: internal consistency, no-signaling, testability, and strengthening of the hypothesis.

**A. Re-derivation of the mathematics (assuming a uniform weight on lists with fixed K)**
1. Uniform weight 1/C(N,K) makes k hypergeometric. Correct.
2. E[x] = p, and 0 = Npq + N(N−1)c gives c = −pq/(N−1). (1) is correct. Var(k) = npq + n(n−1)c = npq(N−n)/(N−1). (3) is correct.
3. Next-yes probability is (K−k)/(N−n) = p − (k−np)/(N−n). (2) is correct for n < N.
4. Blocks: 2[bpq + b(b−1)c] − 2b²c = 2b(pq−c) = 2bpqN/(N−1). Correct.
5. Δ: the exact form is correct. Stirling's correction is (1/12)(1/N − 1/K − 1/(N−K)) nats inside ln C, so the error is O(1/(Npq)). Correct. For N=4, K=2 I get 1.415 and 1.326. Correct.
6. ½(v−1−ln v) with v = 1−f gives −½[f + ln(1−f)] = f²/4 + f³/6 + … Correct for fixed p and f. The submission only sketches the tail control. The published limit below confirms the result when both colors have a fraction bounded below.
7. 1 − 1/1.96² = 0.740 and 1/0.740 = 1.35. Correct.
8. Dimensions, N→∞ at fixed n, and n=N all check.

**B. Errors and gaps**

1. **H2 and H3 conflict (fatal).** H2 says a physical probability is a frequency in the complete list. The probabilities in (1)–(5) are not frequencies in that list. They are weights over C(N,K) alternative lists, of which at most one exists. In particular, (2) is a single-case conditional chance that is never a frequency of the class. H3 therefore brings back a probability law behind the answers, which H2 denies. If the weights are only credences, then (1)–(5) describe an agent's ignorance and not a physical departure from quantum theory.

2. **H2 is not closed under forming classes (fatal).** "Same question, same preparation" also covers disjoint pairs ("were both yes?") and each laboratory's subset of acts. H2 gives each of these its own law, equal to its own final frequency. Conditioning on those laws changes the ensemble, so (1)–(3) no longer follow from p alone. Keeping uniformity over single-answer lists means denying H2 to these other questions. The author admits the reference-class choice is ambiguous but does not resolve it, so N, f and every effect stay undetermined.

3. **The no-signaling check is wrong as a general claim (fatal).** It only covers marginals before any outcome is known. Equation (2) concerns probabilities after outcomes are known.
   - Take an entangled preparation with settings x (Alice) and y (Bob). For each (x,y), "is Bob's answer yes?" is a repeatable question with the same preparation, so it forms a class.
   - No-signaling gives p_{xy} = p_y. After a record known to both, (2) gives Bob's next chance as p_y − (k_{xy} − n_{xy}p_y)/(N_{xy} − n_{xy}).
   - For generic records this depends on Alice's distant choice x. She can signal by choosing x, with no control over outcomes. The bias per trial is of order √(pq n)/(N−n), and it can be accumulated over many unrelated classes.
   - Nothing in H1–H3 excludes these classes. Excluding them is an unstated extra assumption, and no joint dynamics for entangled classes is supplied.
   - "N fixed independently of observers' choices" does not remove this problem. It also conflicts with the hypothesis that observers' questions bring the world into being.

4. **The claimed departure comes from mismatched conditioning.** Independent Bernoulli trials conditioned on ΣX = K have exactly the uniform distribution on lists, hence exactly (1)–(3). Standard quantum theory, conditioned on the same data, predicts the same thing. The submission compares quantities conditioned on K with ones conditioned on a Born parameter. Without conditioning, H1–H3 supply no distribution over K, so they predict no distribution for an actual experiment.

5. **The test assumption contradicts H2.** Detection needs p known independently of the sample, "for example, by a symmetry that the complete record obeys exactly". A value fixed by symmetry before the answers, which the answers must then satisfy, is a law behind the answers. If p instead exists only as K/N, it is unknown until n=N. Given k, the order within a sample is uniform in both models, so with p unknown the ordering carries no information. The claim of detectability therefore rests on an assumption that contradicts H2. Np must also be an integer, so irrational Born values cannot hold exactly.

6. **The hypothesis is strengthened.** "Quantities derive their existence from answers" does not imply "law equals the exact final frequency", finite N per class, or equal weights. The author concedes that √(Npq) spread in K is compatible with the hypothesis and would erase the effect. H3 is listed as assumed, but H1 and H2 also go beyond the source claim.

7. **Consistency with data is empty.** The |z|=1 bound is hypothetical and no dataset is used. "No lower limit on f" means consistency is obtained by making the effect arbitrarily small.

8. **Triviality.** Once H2 and H3 are granted, the problem is an urn drawn without replacement. Everything after that is the textbook finite-population correction.

Minor: "fixed by one integer N" is inaccurate, since p (or K) is also needed in (1)–(4).

**C. Literature search**

I searched for finite frequentism with the Born rule and hypergeometric sampling; "it from bit" with finite bits and sub-binomial or exchangeable answers; Hájek, Humean chance and undermining; and finite exchangeability with hypergeometric–binomial relative entropy. I read the abstract and a machine-extracted summary of 2404.06632. I saw the other items only as search results.

- Result (5) is already published. [Johnson, Gavalakis and Kontoyiannis](https://arxiv.org/abs/2404.06632) ([text](https://ar5iv.labs.arxiv.org/html/2404.06632)) attribute to Harremoës and Matúš the limit ((c−1)/2)(−log(1−s) − s) for c colors, which is (c−1)(s²/4 + s³/6) to leading orders. Setting c=2 and s=f gives (5). They also give Stam's 1978 bounds and non-asymptotic forms.
- Sampling with versus without replacement and finite exchangeability: [Diaconis and Freedman 1980](https://projecteuclid.org/euclid.aop/1176994663) and [Finite de Finetti bounds in relative entropy](https://arxiv.org/abs/2407.12921).
- The premise of H2 (probability as the actual frequency in a finite reference class) is finite frequentism: [Hájek, Mises Redux – Redux](https://link.springer.com/doi/10.1007/BF00276791). In quantum theory, by a different route: [Saunders, Finite Frequentism Explains Quantum Probability](https://arxiv.org/abs/2404.12954).
- "It from bit" and probability: [Leifer](https://arxiv.org/abs/1311.0857); [Wheeler](https://philarchive.org/archive/WHEIPQ); [1306.0545](https://arxiv.org/abs/1306.0545).

KNOWN refers to the quantitative content: (1)–(4) are standard, and (5) is published as above. I did not find the specific packaging of these formulas as a consequence of "it from bit".
