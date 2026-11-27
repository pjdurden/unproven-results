# No-signalling confines precedent-formed law to correlations and makes its CHSH value random

- Hypothesis: #11 Laws form by precedent ([file](../../hypotheses/011-laws-form-by-precedent.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

The hypothesis is ambiguous, so I fix this formulation, called P(m).

- An experiment class is a preparation together with a full measurement context. For two parties the context is the setting pair (x,y), with x,y in {0,1}.
- The first m runs in a class (m ≥ 1) have no precedent. They are lawless, modelled as independent fair draws.
- The result of every later run is copied from a uniformly chosen earlier run of the same class. The new run then becomes a precedent itself.

Outcomes are a,b = ±1. What gets copied can be read in two ways:

- **Joint copying (J):** the pair (a,b) is copied.
- **Parity copying (C):** only the product c = ab is copied. The local outcome a is a fair coin, independent of the settings and the copying history, and b = ac.

## Result

Consider a novel bipartite state with two binary settings per side. Let E_xy be the long-run correlator, and S = E_00 + E_01 + E_10 − E_11.

1. **Joint copying signals.** For fixed x, Alice's long-run marginal depends on Bob's setting with probability exactly

   P(signalling) = 1 − 2·4^(−m).

   This is 1/2 at m = 1 and 7/8 at m = 2.

2. **Parity copying is exactly no-signalling at every finite run number.** The long-run correlators exist, are random, and satisfy

   ⟨E_xy⟩ = 0, Var E_xy = 2/(m+1), ⟨S⟩ = 0, ⟨S²⟩ = 8/(m+1).

   Hence P(S ≥ 2√2) ≤ 1/(m+2). The probability that any of the eight CHSH expressions reaches 2√2 is at most 4/(m+1).

3. **At m = 1 parity copying freezes into a Popescu-Rohrlich (PR) box with probability exactly 1/2.** Otherwise it freezes into a local box.

So this form of precedent cannot reliably generate quantum correlations. Few seeds often give supraquantum boxes, and many seeds give no correlation.

## Why it matters

- The expected anomaly is usually described as early unpredictability. Here the anomaly is permanent: an independent lineage (a separate class with its own seeds) keeps its own random law.
- No-signalling selects what may be copied. Copying whole outcome pairs from context-specific seeds generically fails. Letting only the relation between outcomes carry precedent works.
- Test: look for correlator variance between independent lineages, predicted to be 2/(m+1), with ordinary local marginals.

## Logic

1. **Frozen frequencies.** Fix one class and one ±1 variable z. Suppose k of the m seeds have z = +1. Uniform copying with reinforcement is a Pólya urn with initial content (k, m−k). The fraction of +1 converges almost surely to θ. If 0 < k < m, θ is distributed as Beta(k, m−k). If k = 0 or m, θ = 0 or 1.

2. **Moments.** Since k is Binomial(m,1/2),

   Var θ = ⟨k(m−k)⟩/[m²(m+1)] + Var(k/m)
   = (m−1)/[4m(m+1)] + 1/(4m)
   = 1/[2(m+1)].

   The long-run mean of z is 2θ − 1, with mean 0 and variance 2/(m+1).

3. **Signalling under J.** Fix x. Alice's outcome follows separate, independent urns for y = 0 and y = 1. Let their limits be θ and θ'. Each has an atom of weight 2^(−m) at 0, another at 1, and is otherwise continuous. Equality therefore has nonzero probability only when both limits sit on the same atom:

   P(θ = θ') = 2·(2^(−m))² = 2·4^(−m).

   Otherwise Alice's statistics depend on y. After the frequencies settle, Bob can signal by using one setting over a block of parallel pairs.

4. **No signalling under C.** Let c_1,...,c_N be the parity sequence for any choice of settings. The a_i are iid fair and independent of the c_i and the settings, so Alice's record has probability 2^(−N) for every setting sequence. Conditional on the c_i, the map a_i → b_i = a_i c_i is a bijection, so Bob's record also has probability 2^(−N). Neither record depends on the remote settings. This is exact for all N, including during the lawless phase.

5. **CHSH distribution.** Under C the four E_xy come from independently seeded classes. Their variances add, so ⟨S²⟩ = 4·2/(m+1) = 8/(m+1). Cantelli's inequality gives

   P(S ≥ 2√2) ≤ σ²/(σ²+8) = 1/(m+2), with σ² = 8/(m+1).

   For all eight expressions, let S_j (j = 1,...,4) be the four CHSH combinations with the minus sign on entry j. The eight are ±S_j. Chebyshev gives P(|S_j| ≥ 2√2) ≤ 1/(m+1) for each j, and the union bound gives 4/(m+1). The bound is vacuous for m ≤ 3.

6. **Case m = 1.** Each E_xy equals its seed, ±1, with equal probability. There are 16 equally likely sign tables. The eight with product −1 reach |S_j| = 4 for one j and, with fair marginals, are PR boxes. The eight with product +1 have the form E_xy = α_x β_y and are local. Therefore P(PR) = 8/16 = 1/2. Every PR box violates the Tsirelson bound 2√2.

7. **Checks.**
   - *Dimensions:* m, θ, E and S are all pure numbers.
   - *m = 1:* Var E = 1, as required for a fair ±1 variable. Directly, P(S = 4) = 1/16, below the bound 1/3. Also P(signalling) = 1/2, the chance that two fair signs differ.
   - *m → ∞:* Var E → 0 and S → 0, the statistics of the fair seeds.
   - *Algebraic limit:* |E_xy| ≤ 1, so |S| ≤ 4 always.

8. **Existing bounds.** Measured entangled pairs repeatedly give S between 2 and 2√2, with reproducible laws and marginals compatible with no-signalling.
   - At m = 1 every correlator is ±1. A statistically secure intermediate correlator excludes m = 1 for that class.
   - For any m, Chebyshev gives P(|S| ≥ 2.4) ≤ 8/[5.76(m+1)] ≈ 1.39/(m+1) per independent lineage. Repeated near-Tsirelson values for a prespecified CHSH expression therefore disfavour large m as the sole origin of those correlations.
   - Established states may belong to one old shared lineage, so these data do not directly rule out P(m) for novel states. They do show that P(m) alone does not explain why established correlations are quantum.

## Where the hypothesis is used

- **Absence of prior law:** supplies the m unconstrained seeds. With a fixed prior law, E_xy would be a predetermined number with zero variance between lineages.
- **Drawing from past outcomes:** supplies the Pólya urn in step 1, and hence the permanent spread 2/(m+1). Without reinforcement, independent fair draws would give E_xy = 0 and no signalling even under J.
- **Similar preparation defined by context:** gives independent urns for different setting pairs. This drives both the signalling result and the CHSH spread.

## Extra inputs

- Pólya urn convergence to a Beta variable: standard.
- Cantelli, Chebyshev and union bounds: standard.
- CHSH inequality, Tsirelson bound, PR-box definition: standard.
- Long-run operational no-signalling, used to reject J: standard principle, imposed in addition to the hypothesis.
- Seeds are fair and independent across runs and contexts: assumed.
- Uniform copying with reinforcement, with no memory decay: assumed.
- Precedents are globally accessible, and runs of a class have a definite order: assumed. No mechanism or Lorentz-covariant ordering is supplied.
- Full setting pairs define distinct classes, and nearby settings do not share precedents: assumed.
- Local marginals are fair under C, as if set by an older unbiased local lineage: assumed.
- C is one sufficient no-signalling rule. I do not claim it is the only one.

## Weakest step

The weakest step is giving each setting pair an independent class. If precedent attaches to the quantum state alone, or transfers between related settings or states, the four correlators become dependent. The formula for ⟨S²⟩ and the PR probability 1/2 would then change, as could the signalling probability. Fair seeds are the next weakest input: "no prior law" need not imply any probability distribution. Given P(m), steps 1 to 6 are exact or rigorous bounds, but the choice of P(m) is a modelling decision not forced by Smolin's hypothesis. This is a derivation within that model, not a proof about nature.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

The arithmetic is correct. The failures are in how the hypothesis is used, in the title claim, in the observational test, and in one counterfactual statement.

**Errors and gaps**

1. **The headline claim is not derived, and a counterexample exists.** The title says no-signalling "confines precedent-formed law to correlations". "Why it matters" says "No-signalling selects what may be copied."
   - The submission shows only that one rule (J) signals and another (C) does not.
   - Counterexample: copy a from an urn labelled by x alone, and copy b from an independent urn labelled by y alone. Every record is independent of the remote setting, so this is exactly no-signalling. Precedent then lives entirely in the local marginals and none in the correlations, which is the reverse of the title.
   - A second counterexample: copy whole response tables (a_0,a_1,b_0,b_1) from one urn per state. This copies joint outcomes and is no-signalling.
   - Both use other class definitions than the submission's setting-pair classes. But those classes are the author's choice, so no-signalling alone does not give the title. "I do not claim it is the only one" contradicts the title.

2. **Reading C contradicts P(m).**
   - P(m) says "the result of every later run is copied". Under C, the local outcome a is never copied. It is a fresh fair coin in every run forever, fixed by a prior stochastic law.
   - A novel state with that law does not satisfy "obeys no prior law" or "outcomes are drawn from past outcomes". C is therefore not a reading of the hypothesis. It is precedent for c plus a fixed, precedent-free law for a.
   - The "older unbiased local lineage" does not repair this, because classes are defined to be full (x,y) contexts. It needs a second, setting-local kind of class.
   - Results 2 and 3 rest on this. "Given P(m), steps 1 to 6 are exact" is false as stated: steps 4 to 6 need C as well.

3. **The counterfactual in "Where the hypothesis is used" is wrong.** It says "Without reinforcement, independent fair draws would give E_xy = 0."
   - Removing reinforcement is not removing copying. Uniform copying from the m seeds alone gives E = 2k/m − 1.
   - Then Var E = 4·(1/4m) = 1/m, not 0. At m = 1 it equals the Pólya result.
   - Under J, this non-reinforced copying signals with probability 1 − Σ_k [C(m,k)2^(−m)]² = 1 − C(2m,m)/4^m, which is nonzero for every m ≥ 1.
   - So permanent random correlators and J-signalling do not need the Pólya urn. Only the specific factor 2/(m+1) does. This misattributes the mechanism.

4. **"Lawless" seeds are given a law.** Fair iid draws are a definite prior probability law.
   - "With a fixed prior law, E_xy would be … zero variance" holds only if that law also governs the later runs. Seeds drawn from a known fixed p, then copied, still give Var θ = p(1−p)·2/(m+1) > 0.
   - So the spread comes from finite seeds plus copying, not from lawlessness. The fairness assumption is disclosed, but this attribution is wrong.

5. **The proposed test does not discriminate.**
   - It asks for "correlator variance between independent lineages". Precedents are assumed globally accessible, so two labs running the same class share one urn. Independent lineages must be different states or contexts.
   - Ordinary quantum correlators also vary across contexts. For a singlet with independent isotropic axes, E = −cosθ is uniform on [−1,1], so Var E = 1/3 with fair marginals. That equals 2/(m+1) at m = 5.
   - The variance must be taken about the quantum prediction for each context. The submission does not say so.

6. **The m = 1 exclusion ignores noise.** "A statistically secure intermediate correlator excludes m = 1" needs perfect preparation, perfect detection and an uncontaminated class. Noise, or a mixture of classes, pulls |E| below 1 even at m = 1.

7. **The regime conflicts with the cited source.** I read Smolin's Section 3 through an ar5iv text extraction, not the full PDF, whose fetch was unreadable.
   - It says that if the first random outcome were a precedent it would fix all later ones. It therefore restricts precedence to "cases in which the number of precedents of a measurement is large", with a different rule (simplest induced rule, after Müller) in the interim.
   - Step 6 (m = 1, the PR-box headline) is thus the case Smolin excludes. The freezing pathology is already noted there qualitatively. The submission does not mention this.
   - Findings 1 to 6 do not depend on this one.

**Step-by-step derivation check**

- **Step 1:** Correct. Pólya urn (k, m−k) → Beta(k, m−k) almost surely, with atoms at k = 0 and k = m.
- **Step 2:** Correct. ⟨k(m−k)⟩ = m(m−1)/4. So Var θ = (m−1)/[4m(m+1)] + 1/(4m) = 1/[2(m+1)], and Var(2θ−1) = 2/(m+1).
- **Step 3:** Correct in the model. Two independent limits coincide only on a shared atom, so P = 2·4^(−m). This is for one fixed x and one direction only, as stated.
- **Step 4:** Correct for C. a is iid fair and independent of c, and a → ac is a bijection given c, so both local records are uniform.
- **Step 5:** Correct. σ² = 8/(m+1). Cantelli gives 1/(m+2). Chebyshev plus a union over four S_j gives 4/(m+1), vacuous for m ≤ 3.
- **Step 6:** Correct in the model. Eight of 16 tables have product −1 and give |S_j| = 4. The eight with product +1 factor as α_xβ_y. P = 1/2.
- **Step 7:** Dimensions are trivial. The m = 1 and m → ∞ limits are correct.
- **Step 8:** 8/5.76 = 1.389, so the bound is correct. See finding 6 for the m = 1 inference.
- **Cited theorems:** Pólya/Beta, Cantelli, Chebyshev, CHSH, Tsirelson and the PR box all exist. The probability bounds are applied correctly.

**Extra assumptions, separate from the hypothesis:** fair iid seeds; uniform reinforced copying; full-setting-pair classes; no transfer between nearby settings; global access and run ordering; C's fixed local coin; no-signalling; ideal noiseless runs (not disclosed).

**Triviality:** Once C and fair seeds are imposed, results 2 and 3 are textbook Pólya moments plus a count of 16 sign tables. Little of it tests Smolin's hypothesis.

**Searches** (no tool gave full-literature coverage)
- Smolin precedence with no-signalling, CHSH and Pólya urn
- Pólya reinforcement with PR boxes and precedence
- random PR-box correlators, memory and signalling
- critiques of precedence, small ensembles, lock-in, Bell
- urn models of measurement, habit-taking, Born rule

I found no publication of the 2/(m+1) correlator variance, the 1 − 2·4^(−m) signalling probability, or the PR probability 1/2.

**Closest prior work**
- Smolin, Precedence and freedom in quantum physics: https://arxiv.org/abs/1205.3707 (text used: https://ar5iv.labs.arxiv.org/html/1205.3707)

Found in search results only, not read:
- Revised version: https://ijqf.org/wp-content/uploads/2014/09/Smolin-precedence-revised.pdf
- Smolin, Temporal naturalism: https://arxiv.org/pdf/1310.8539
- Critical discussion of Smolin: https://ijqf.org/wp-content/uploads/2020/09/IJQF2020v6n4p2.pdf
- Impossibility of memory in hidden-signaling models: https://arxiv.org/pdf/2005.11340
- Feats, Features and Failures of the PR-box: https://arxiv.org/pdf/quant-ph/0603017
- Survey of random processes with reinforcement: https://arxiv.org/abs/math/0610076
