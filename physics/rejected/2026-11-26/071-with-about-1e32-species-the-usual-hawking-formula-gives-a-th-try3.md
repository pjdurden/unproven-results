# With about 1e32 species, the usual Hawking formula gives a threshold black hole a temperature over 1e13 Planck masses

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [071-with-about-1e32-species-the-usual-hawking-formula-gives-a-th-try3.lean](071-with-about-1e32-species-the-usual-hawking-formula-gives-a-th-try3.lean)

## Result
The Hawking temperature of a black hole of mass M is T = M_P^2 / (8 π M). Here M_P = 1.22e19 GeV is the observed Planck mass, so G = 1/M_P^2. Apply this formula to a black hole whose mass equals the formation threshold M = Λ. If the hypothesis holds, two things are true:

1. T > 10^13 · M_P. The temperature is more than 13 orders of magnitude above the Planck mass.
2. T > 10^29 · Λ. The temperature is more than 29 orders of magnitude above the black hole's own mass.

A black hole that is hotter than its own mass cannot release even one thermal quantum and keep any mass. So if there are about 1e32 species, the ordinary four-dimensional Hawking formula, with the observed Newton constant, says nothing consistent about the lightest black holes the model predicts.

## How it follows from the hypothesis
1. The threshold is the cutoff (`bh_at_cutoff`). So T = M_P^2 / (8 π Λ), and both inequalities become statements comparing M_P^2 with Λ.
2. Since π ≤ 4, we get π^2 ≤ 16. Together with the hypothesis lower bound N ≥ 10^31, this gives 64 π^2 · 10^26 < N.
3. Multiply by Λ^2 > 0 and use the species bound Λ^2 N = M_P^2. This gives (8 π · 10^13 · Λ)^2 < M_P^2.
4. Both sides are positive, so 8 π · 10^13 · Λ < M_P. Multiply by M_P and clear the positive denominator 8 π Λ. This gives T > 10^13 · M_P.
5. Similarly, π ≤ 4 and N ≥ 10^31 give 8 π · 10^29 < N. Multiply by Λ^2 and use the species bound again. This gives 10^29 · Λ · 8 π Λ < M_P^2, which means T > 10^29 · Λ.

## Why the hypothesis is needed
Take a world with a single species (N = 1). Then Λ = M_P, and T = M_P / (8 π), which is far below 10^13 · M_P. In general, T/Λ = N/(8π), so the size of T depends entirely on how many species there are. The Result holds exactly when N > 8π · 10^29 ≈ 2.5e30. It needs only the lower half of the hypothesis, so it is strictly weaker than the hypothesis and does not imply it back.

```lean
/-- Standard four-dimensional Hawking temperature, with the observed Planck mass,
of a black hole whose mass is the formation threshold: `T = M_P^2 / (8 π M)`. -/
def hawkingTemp (w : World) : ℝ :=
  w.planckMass ^ 2 / (8 * Real.pi * w.bhThreshold)

/-- The threshold black hole is hotter than `10^13` Planck masses and hotter than
`10^29` times its own mass. -/
def Result (w : World) : Prop :=
  (10 : ℝ) ^ 13 * w.planckMass < hawkingTemp w ∧
    (10 : ℝ) ^ 29 * w.bhThreshold < hawkingTemp w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The two inequalities in the English match `Result`: T > 10^13·M_P and T > 10^29·Λ. But the English adds things `Result` does not say. It claims the black hole "cannot release even one thermal quantum and keep any mass." It also claims the ordinary 4D Hawking formula "says nothing consistent about the lightest black holes the model predicts." Neither is formalized. So the English claims more than `Result`, and the answer is NO.

- **FROM_WILD:** Under the modelling assumptions, T = M_P²/(8πΛ) = N·Λ/(8π). The proof itself shows `Result` is exactly the condition N > 8π·10^29. So `Result` restates the lower half of the hypothesis (N ≳ 10^31) after substituting the species bound. It is a rescaled restatement and adds no physics. The single-species counterexample shows only that N appears in the formula, which is trivial.

- **The large temperature comes from a modelling error.** `bh_at_cutoff` sets the black hole's *mass* equal to Λ. In the source papers, Λ = M_P/√N sets the *size* of the smallest semiclassical black hole (radius ~ √N/M_P). That makes its mass ~ M_P²/Λ ~ √N·M_P, and its Hawking temperature ~ Λ, which is consistent. With 4D G = 1/M_P², a black hole of mass Λ ≪ M_P is far below anything semiclassical. That is true even with one species, so it is old news that the formula fails there. The "hotter than its own mass" result is an artifact of the wrong identification. It is not a consequence of having 10^32 species.

- **NOVELTY:** Dvali (arXiv:0806.3801) states that black holes lighter than ~M_P√N must be non-Einsteinian. The Dvali–Redi paper (arXiv:0710.4344) works with black holes of mass ~M_P²/μ and temperature T ~ μ. Dvali–Gomez–Lüst (arXiv:1206.2365) states that L_species = √N·L_P sets the size of the lightest black hole. So the literature already says the 4D formula with the observed G cannot be applied at mass ~Λ.
- Searched: "Dvali species black hole smallest size sqrt(N)/M_P Hawking temperature cutoff mass".
- Sources: [arXiv:0706.2050](https://www.arxiv.org/abs/0706.2050), [arXiv:0710.4344](https://web3.arxiv.org/abs/0710.4344), [arXiv:0806.3801](https://ar5iv.labs.arxiv.org/html/0806.3801), [arXiv:1206.2365](https://web3.arxiv.org/pdf/1206.2365)

- **Verdict:** Do not keep.
