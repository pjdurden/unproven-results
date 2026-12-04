# With about 1e32 species, the black-hole threshold lies above the electroweak scale and below one third of the LHC collision energy

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [071-with-about-1e32-species-the-black-hole-threshold-lies-above-try1.lean](071-with-about-1e32-species-the-black-hole-threshold-lies-above-try1.lean)

## Result
In any World obeying the species bound, if about 1e32 species exist, then the threshold for making microscopic black holes is trapped in a narrow window:

- it is above the electroweak scale, 246 GeV, so black-hole production cannot interfere with established electroweak physics;
- it is below one third of the LHC's 13.6 TeV collision energy, since 3 · E_BH < 13,600 GeV.

This means the LHC has more than a factor of three in energy above the threshold. The model therefore predicts black-hole production that is plentiful at the LHC, not borderline. The model's black-hole formation rule, combined with LHC data, would rule it out.

## How it follows from the hypothesis
1. Substitute the observed Planck mass into the species bound. This gives Λ² · N = (1.22e19)² = 1.4884e38 GeV².
2. The hypothesis gives N ≥ 1e31. Multiplying by Λ² ≥ 0 gives Λ² · 1e31 ≤ Λ² · N = 1.4884e38, so Λ² ≤ 1.4884e7.
3. The hypothesis also gives N ≤ 1e33. In the same way, Λ² ≥ 1.4884e38 / 1e33 = 148,840.
4. Since Λ > 0 and Λ² ≥ 148,840 > 246² = 60,516, we get Λ > 246 GeV.
5. Since Λ > 0 and Λ² ≤ 1.4884e7 < (13600/3)² ≈ 2.055e7, we get 3Λ < 13,600 GeV.
6. Black holes form at the cutoff, so E_BH = Λ, and both bounds carry over to the threshold.

## Why the hypothesis is needed
With a single species (N = 1), the species bound sets the cutoff at the full Planck mass, 1.22e19 GeV. Three times that is far above 13,600 GeV. So the result fails, and only the huge species count brings the threshold down into collider range.

```lean
/-- The black-hole formation threshold lies above the electroweak scale (246 GeV)
and below one third of the LHC collision energy (13.6 TeV). -/
def Result (w : World) : Prop :=
  246 < w.bhThreshold ∧ 3 * w.bhThreshold < 13600
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline sentence matches `Result`: 246 < E_BH and 3·E_BH < 13600. The longer English write-up claims more than that, though. Three claims have no counterpart in `Result`:
  - It says black-hole production "cannot interfere with established electroweak physics". `Result` says nothing about this.
  - It says the model "predicts black-hole production that is plentiful at the LHC, not borderline". Nothing about cross-sections or production rates is formalized, and having 3× the threshold energy in the collision is not the same as plentiful production. Parton luminosities make the effective energy much lower.
  - It says "LHC data would rule it out". No data appears in the model, so `Result` can't show this.
  
  Because the English claims more than `Result` states, the answer is NO.
- **FROM_WILD:** `Result` only restates the hypothesis. The species bound in the model gives Λ = M_P/√N, so N ∈ [1e31, 1e33] gives Λ ∈ [~386 GeV, ~3.86 TeV] by arithmetic alone. Both bounds in `Result` are loose checks on that interval (246 < 386 and 3·3860 < 13600). The hypothesis as written already says "so the true scale of quantum gravity is near 1 TeV". `bh_at_cutoff` is a modelling assumption that sets E_BH = Λ by definition. The proof adds no physics beyond the assumed N, the assumed bound and a square root. The `notAlways` check (N = 1) only shows that the hypothesis is used at all, not that it is used in a substantive way.
- **NOVELTY:** This is the main published claim of the source papers. Dvali–Redi say that N ~ 1e32 species lower the gravity cutoff to M_P/√N ~ TeV, so LHC collisions would probe quantum gravity and could produce black holes. The 1e32 figure is an input there, not a derived result. Search: "Dvali 10^32 species black holes LHC TeV species bound". Sources:
  - [arXiv:0706.2050](https://arxiv.org/abs/0706.2050)
  - [arXiv:0710.4344](https://arxiv.org/abs/0710.4344), "Black Hole Bound on the Number of Species and Quantum Gravity at LHC"
  - [arXiv:0806.3801](https://arxiv.org/pdf/0806.3801)
  - [arXiv:0905.1709](https://arxiv.org/pdf/0905.1709)
- **Verdict:** Don't keep it. It's an arithmetic restatement of a well-known claim, and its English write-up claims more than the theorem proves.
