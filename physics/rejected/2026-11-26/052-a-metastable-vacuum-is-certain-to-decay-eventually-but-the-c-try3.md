# A metastable vacuum is certain to decay eventually, but the chance it has already decayed in our past light cone is below 10^-500

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [052-a-metastable-vacuum-is-certain-to-decay-eventually-but-the-c-try3.lean](052-a-metastable-vacuum-is-certain-to-decay-eventually-but-the-c-try3.lean)

## Result
Treat bubble nucleation as a Poisson process with one expected bubble per four-volume 1/Γ. The probability that no bubble has nucleated in a past-light-cone four-volume of size T⁴ is then S(T) = exp(-Γ T⁴). Take the age of the universe to be T₀ = 1.38 × 10¹⁰ years. The Result has three parts:

1. **Decay is certain in the long run:** S(T) → 0 as T → ∞.
2. **Some chance that decay has already happened:** 1 - S(T₀) > 0.
3. **That chance is tiny:** 1 - S(T₀) < 1/(10¹⁰⁰)⁵ = 10⁻⁵⁰⁰.

So the universe is certain to decay eventually. The chance that a bubble has already nucleated somewhere in our past light cone is greater than zero but less than 10⁻⁵⁰⁰.

## How it follows from the hypothesis
1. **Part 1 uses Γ > 0.** For T ≥ 1 we have T ≤ T⁴, so T⁴ → +∞. Then Γ·T⁴ → +∞, so -Γ·T⁴ → -∞, and its exponential tends to 0. Hence S(T) → 0.
2. **Part 2 also uses Γ > 0.** It gives Γ·T₀⁴ > 0, so exp(-Γ T₀⁴) < exp 0 = 1, and therefore 1 - S(T₀) > 0.
3. **The lifetime data bound Γ.** The hypothesis gives Γ τ⁴ = 1 and τ ≥ 10¹³⁸. Since (10¹³⁸)⁴ ≤ τ⁴, it follows that Γ·(10¹³⁸)⁴ ≤ 1.
4. **A general lemma.** Take x > 0 with 138⁴ < x²⁰ and Γ·(x¹³⁸)⁴ ≤ 1. The ring identity Γ·(138x⁸)⁴·(x¹⁰⁰)⁵·x²⁰ = Γ·(x¹³⁸)⁴·138⁴ ≤ 138⁴ < x²⁰ gives Γ·(138x⁸)⁴·(x¹⁰⁰)⁵ < 1.
5. **Apply the lemma with x = 10.** The condition 138⁴ < 10²⁰ is a small numerical check, and step 3 supplies the other condition. Since T₀ = 138·10⁸, this gives Γ T₀⁴ · (10¹⁰⁰)⁵ < 1.
6. **Finish part 3.** From e^y ≥ 1 + y with y = -Γ T₀⁴ we get 1 - S(T₀) ≤ Γ T₀⁴. Multiply both sides by (10¹⁰⁰)⁵ and use step 5: (1 - S(T₀))·(10¹⁰⁰)⁵ < 1. Dividing by (10¹⁰⁰)⁵ gives the bound.

## Why the hypothesis is needed
Parts 1 and 2 both need a strictly positive decay rate. In any World with Γ = 0, S is identically 1, so 1 - S(T₀) = 0 and the Result fails. The `needs` proof uses such a world: the same toy potential and wall profile, but with Γ = 0, which the structure allows.

Part 3 needs the quantitative lifetime claim τ ≥ 10¹³⁸. Without that bound Γ could be large, and the decay probability could then be close to 1.

So the Result depends on the metastability content: a nonzero tunnelling rate whose size is fixed by the 10¹³⁹-year lifetime. It does not use the wall-speed conjunct.

```lean
/-- Probability that no true-vacuum bubble has nucleated in a past-light-cone
four-volume of size `T⁴` (Poisson nucleation at rate `Γ`). -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- Age of the universe, 1.38 × 10¹⁰ years. -/
def ageOfUniverse : ℝ := 138 * 10 ^ 8

def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  0 < 1 - survival w ageOfUniverse ∧
  1 - survival w ageOfUniverse < 1 / ((10 : ℝ) ^ 100) ^ 5
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English body states the same three parts as `Result`: S(T) → 0, 1 − S(T₀) > 0, and 1 − S(T₀) < 10⁻⁵⁰⁰. The headline says "a metastable vacuum" in general, which is too broad: the 10⁻⁵⁰⁰ figure holds only for a vacuum with a lifetime of at least 10¹³⁸ years. The body makes that condition clear, so I count it as a match, but the headline should be fixed.

**FROM_WILD: NO.** The Result restates the hypothesis's number and adds no physics. Specifically:
- **Part 1** is just exp(−cT⁴) → 0 for any c > 0. The hypothesis is used only to get Γ > 0, and the Poisson survival function is a modelling choice made by definition.
- **Part 2** also needs only Γ > 0.
- **Part 3** is unit arithmetic. Γ·T₀⁴ = (T₀/τ)⁴ ≤ (1.38×10¹⁰ / 10¹³⁸)⁴ ≈ 10⁻⁵¹², and that is below 10⁻⁵⁰⁰. "Lifetime of 10¹³⁹ years" and "negligible chance of decay within 10¹⁰ years" are the same statement in different words.
- Any positive Γ below about 10⁻⁵⁴² would give the same result. Metastability, tunnelling and the Standard Model potential play no part. The bubble-wall conjunct is unused, as the write-up admits.
- The 10⁻⁵⁰⁰ figure is fragile even as physics. The Lean model reads "about 10¹³⁹ years" as 10¹³⁸ to 10¹⁴⁰, but the paper's own 95% lower bound is 10⁵⁸ years. With that bound the probability is only below about 10⁻¹⁹². So the "tiny" figure depends on a ±1-order band that the authors never claimed.
- The flat T⁴ four-volume ignores cosmic expansion. That is acceptable for an order-of-magnitude estimate, but it is another modelling assumption.

**NOVELTY: KNOWN.** The literature routinely computes the chance of decay in our past light cone as Γ times the four-volume, roughly Γ·T₀⁴, and finds it extraordinarily small. Buttazzo et al. plot the probability of decay up to now and call it "spectacularly small". Other analyses use the same Γ × light-cone-volume estimate. I did not find the exact 10⁻⁵⁰⁰ number, but the claim follows directly from the 10¹³⁹-year lifetime in the source paper's abstract.

**Verdict:** not worth keeping. It is a trivial unit conversion of a number already in the hypothesis.

Sources:
- [arXiv:1707.08124 (abstract: lifetime 10¹³⁹ years, 95% CL > 10⁵⁸ years)](https://arxiv.org/abs/1707.08124)
- [arXiv:1403.6535 (Buttazzo et al., decay probability in our past light cone)](https://arxiv.org/pdf/1403.6535)
- [arXiv:1307.3536](https://arxiv.org/pdf/1307.3536)
- [arXiv:1512.01222 (decay rate × light-cone volume, p ≪ 1)](https://arxiv.org/pdf/1512.01222)
- [arXiv:2509.03369 (probability = nucleation rate × past light-cone four-volume)](https://arxiv.org/pdf/2509.03369)
- [Rajantie & Stopyra, SM vacuum decay in de Sitter](https://discovery.ucl.ac.uk/10068103/1/Stopyra_Standard%20model%20vacuum%20decay%20in%20a%20de%20Sitter%20background_VoR.pdf)
- [Princeton PACM note](https://pacm.princeton.edu/document/720)
