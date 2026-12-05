# Under IIT, an n-element system has at most n² bits of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [096-under-iit-an-n-element-system-has-at-most-n-bits-of-experien-try2.lean](096-under-iit-an-n-element-system-has-at-most-n-bits-of-experien-try2.lean)

## Result
Take any world where the hypothesis holds, and any system in it with nonzero integrated information. That system has experience. Its amount of experience is strictly positive and at most n² log 2 nats (n² bits), where n is the number of binary elements. The bound holds for every mechanism and every current state, so a system of fixed size cannot have an unbounded amount of experience. The hypothesis by itself puts no upper limit on the amount of experience. The ceiling comes from combining the hypothesis with the way causal marginalisation works.

## How it follows from the hypothesis
1. **Fibre count** (`fiber_card_le`). Fix a source set M. The states that agree with x outside M differ only in their values on M, so there are at most 2^|M| of them.
2. **One element under the cut** (`cut_lower`, `cut_upper`). Take a target element i. Its cut mechanism is a sum over that fibre divided by 2^|M|.
   - ON-probability: the sum includes the actual state x, so the cut value is at least p_i(x)/2^|M|, which is at least p_i(x)/2^n.
   - OFF-probability: by step 1, 1 − cut ≥ (Σ_fibre (1 − p_i z))/2^|M| ≥ (1 − p_i(x))/2^n.
   - Elements that are not targets are unchanged, so they meet both bounds trivially.
3. **Effect repertoire** (`prod_le_of`, `factor_lower`, `eff_lower`). The effect repertoire is a product of n such factors. Each cut factor is at least the intact factor divided by 2^n. So Q(y) ≥ P(y)/(2^n)^n for every y.
4. **Intrinsic difference** (`idiff_le_of`). Suppose 0 ≤ P ≤ 1 and Q ≥ P/C with C ≥ 1. Then every term P·log(P/Q) is at most log C. Where P = 0 the term is 0. Where P > 0 we have P/Q ≤ C and P ≤ 1. So the supremum is at most log C.
5. **One cut** (`phiCut_le`). The φ of a cut is a minimum, so it is at most the effect loss. By steps 3 and 4 that loss is at most log((2^n)^n) = n² log 2 (`logC`).
6. **Φ** (`bigPhi_le`). If an admissible cut exists, Φ is at most that cut's φ, because the index set is finite and therefore bounded below. If no cut exists, Φ = 0, which is below the bound.
7. **Applying the hypothesis** (`main`). If Φ > 0, the hypothesis says the system has experience and that its quantity equals Φ. So the quantity is positive (because Φ > 0) and at most n² log 2 (by step 6).

## Why the hypothesis is needed
Without the hypothesis, the quantity of experience is a free field of a world. In `wBig`, every system is the self-copying element, which has Φ > 0, and each system gets 2 nats of experience. That is more than 1² · log 2 ≈ 0.693, so `Result` fails there (`needs`). The bound holds only because the hypothesis makes quantity equal Φ, and step 6 caps Φ.

```lean
/-- In this world, every system with nonzero integrated information has experience.
The amount is positive and at most n² log 2 nats (n² bits), where n is the number of
its elements. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, 0 < bigPhi (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i ∧
      w.quantity i ≤ ((w.sys i).n : ℝ) ^ 2 * Real.log 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH: NO.** The English says "Under IIT, an n-element system has at most n² bits of experience." Result is narrower in two ways:
  - It covers only systems with Φ > 0. It says nothing about the rest. The body text admits this, but the headline does not.
  - The bound is on this file's simplified Φ, not on IIT's Φ. That Φ is system-level only, takes a max-based intrinsic difference, and minimises over cause and effect losses. In IIT 4.0, the amount of experience is the structure Φ: a sum over distinctions and relations. Zaeemzadeh & Tononi show that sum can grow faster than exponentially in n ("hyper-astronomical" values). So "under IIT, at most n² bits" is false as a statement about IIT. It holds only for the toy proxy.
- **FROM_WILD: NO.** Everything with substance in the proof is a fact about the defined function `bigPhi`, proved from the definitions alone:
  - the fibre count;
  - the factor-by-factor bound on the cut mechanism (no factor drops below 1/2^n of the intact one);
  - log C bounding the intrinsic difference.

  The hypothesis does one thing: it sets quantity = Φ (plus conscious = True). That is a substitution, so its role is decorative. The `wBig` example only shows that quantity is a free field until something ties it to Φ. It does not show the wild claim is doing any work. Any definition that set quantity equal to a bounded function would give the same result. Positivity is just Φ > 0 read back out.
- **NOVELTY: KNOWN.** Upper bounds on integrated information in terms of the number of units are already published, and Result is a crude version of them:
  - Zaeemzadeh & Tononi, "Upper bounds for integrated information", PLOS Comput Biol 2024 (doi 10.1371/journal.pcbi.1012323).
  - Within IIT 4.0, the number of units in a complex limits the number and strength of its distinctions and relations.
  - The idea that integrated information cannot exceed the information the whole system generates is a long-standing general requirement on Φ-type measures. For this system-level proxy, its natural form is roughly n bits per step. That makes n² bits loose rather than new.
- **Verdict:** not worth keeping. It is a loose bound on a toy Φ proxy, and the label "consciousness" is attached by definition.
- **Search run:** "upper bound integrated information Φ number of elements n bits maximum IIT".

Sources:
- https://arxiv.org/abs/2305.09826
- https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11326638/
- https://ideas.repec.org/a/plo/pcbi00/1012323.html
- https://arxiv.org/pdf/2412.10626
- https://www.ncbi.nlm.nih.gov/pmc/articles/PMC4721632/
