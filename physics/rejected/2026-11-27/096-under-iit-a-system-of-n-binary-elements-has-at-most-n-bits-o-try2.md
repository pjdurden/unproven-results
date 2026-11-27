# Under IIT, a system of n binary elements has at most n² bits of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [096-under-iit-a-system-of-n-binary-elements-has-at-most-n-bits-o-try2.lean](096-under-iit-a-system-of-n-binary-elements-has-at-most-n-bits-o-try2.lean)

## Result

Assume the hypothesis: any system with Φ > 0 has experience, and its quantity of experience equals Φ. Then a system's size caps how much experience it can have. Take any system of n binary elements with positive integrated information. Its quantity of experience is strictly positive and at most n² · ln 2 nats, which is n² bits. So under the hypothesis a small circuit cannot have a large amount of experience. For example, a system with more than k² bits of experience must have more than k elements. The bound holds for every mechanism, every current state and every system size. It comes only from how a directed cut acts on a system.

## How it follows from the hypothesis

1. `one_le_two_pow'`, `card_le'`: 1 ≤ 2^k, and the source set M of a cut has at most n elements.
2. `count_agree`, `sum_agree`: Fix the elements outside M to their current values. Exactly 2^|M| global states remain. The proof builds an explicit bijection with the maps M → Bool.
3. `le_sum_agree`, `one_sub_agree`: The noising sum includes the actual input, so the sum is at least the actual term. The sum has exactly 2^|M| terms, so one minus the averaged ON-probability equals the average of the OFF-probabilities.
4. `scale`, `cut_lo`, `cut_hi`: After any directed cut, each element's ON-probability is at least 2^(−n) times its intact value, and the same holds for its OFF-probability. For targets this follows from steps 2 and 3. For non-targets the probabilities do not change.
5. `prod_le_gen`, `prod_le_aux`, `fac_bounds`, `eff_nonneg`, `eff_le_one`, `eff_ratio`: Multiply the n factors. Each intact effect repertoire value P(y) lies in [0,1], and P(y) ≤ 2^(n·n) · Q(y), where Q is the cut repertoire.
6. `term_le`, `idiff_eff_le`: If P(y) > 0, then Q(y) > 0 and log(P/Q) ≤ n² log 2. Since P ≤ 1, every term P log(P/Q) is at most n² log 2, so the effect intrinsic difference is at most n² log 2 too.
7. `phiCut_le`, `bigPhi_le`: The φ of a cut is a minimum that includes the effect loss, so φ ≤ n² log 2. Φ is an infimum over a finite set of cuts, so Φ ≤ n² log 2. If there are no cuts, Φ = 0, which also meets the bound.
8. `main`: For a system with Φ > 0, the hypothesis gives quantity = Φ. So the quantity is positive (because Φ > 0) and at most n² log 2 (by step 7).

## Why the hypothesis is needed

In a World the phenomenal fields are free. Take a world where every system is the one-element self-copier, which has Φ > 0, and give each system 2 nats of experience. That world breaks the cap, because 2 > 1² · ln 2 (since ln 2 ≤ 1). Only the claim that quantity of experience equals Φ ties the amount of experience to the number of elements. Step 7 then shows that the cut structure keeps Φ within the n²-bit bound.

```lean
/-- Under IIT, every system with positive integrated information has a positive amount
of experience, and that amount is at most n² bits (n² · ln 2 nats), where n is the
number of binary elements of the system. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, 0 < bigPhi (w.sys i) →
    0 < w.quantity i ∧ w.quantity i ≤ ((w.sys i).n : ℝ) ^ 2 * Real.log 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Verdict: don't keep it.** The Lean result is a math bound on a toy Φ, with one line of hypothesis tacked on. It is not a physics consequence of IIT.

**Match.** The Lean `Result` says only this: for each i with `bigPhi > 0`, we get `0 < quantity i ≤ n²·ln 2`. The English goes further in three ways:
- **"Under IIT" is wrong.** `bigPhi` is a homemade, system-level stand-in. It uses one-shot directed cuts, a uniform-noise "intrinsic difference", and the min of cause and effect loss. It has no mechanism-level φ, no cause-effect structure, no exclusion and no maximal-complex search. It is not the Φ of IIT 4.0. So a bound on it says nothing about Φ "under IIT", and the claim "a small circuit cannot have a large amount of experience" holds only for this proxy.
- **The n² is a loose artifact.** Only the targets (Mᶜ) are noised, and each target's ratio is at most 2^|M|. That gives about |M|·|Mᶜ| ≤ n²/4 bits. The headline treats a loose bound on a toy measure as a physical cap.
- **The headline drops a conjunct.** The title leaves out the positivity part. That part is trivial anyway (Φ > 0 is the premise).

Since I'm unsure, I answer NO.

**From the wild part.** No. All the real content is `bigPhi_le`: Φ ≤ n² ln 2. That is a fact about a function defined in the file, proved from the cut construction alone, with no use of the hypothesis. The hypothesis does one thing: it rewrites `quantity = bigPhi`. The positivity comes straight from the premise Φ > 0. The section "why the hypothesis is needed" only shows that the phenomenal fields are free variables. That is true of any identity hypothesis, so it is decorative. The wild part (Φ ≠ 0 implies experience, and quality is intrinsic to causal structure) carries no weight. The `conscious` and `quality` fields are never used.

**Novelty.** Bounding Φ by system size is an established topic in IIT. Zaeemzadeh & Tononi, "Upper bounds for integrated information" (PLOS Comput Biol 2024; arXiv 2305.09826), derives size-dependent ceilings on IIT 4.0 quantities. A crude bound for a toy measure is not new. A 2025/26 preprint (arXiv 2610.02219) goes the other way: it shows families of systems where Φ grows without limit as size grows. I found no source for the exact n²-bit statement, but it is a weaker, routine variant of known results.

Searches: "upper bounds for integrated information Zaeemzadeh Tononi number of units".

Sources:
- [Upper bounds for integrated information (arXiv)](https://arxiv.org/abs/2305.09826)
- [PMC version](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11326638/)
- [arXiv 2610.02219: substrates with arbitrarily large integrated information](https://arxiv.org/pdf/2610.02219)
- [Adversarial test 2025 (PubMed 40307561)](https://pubmed.ncbi.nlm.nih.gov/40307561/)
