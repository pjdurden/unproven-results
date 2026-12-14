# Proton decay requires a lighter positive particle and a particle under half the proton mass

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [067-proton-decay-requires-a-lighter-positive-particle-and-a-part-try1.lean](067-proton-decay-requires-a-lighter-positive-particle-and-a-part-try1.lean)

## Result
Suppose protons decay and baryon number is violated. Then the world must contain two kinds of particle:
1. a particle species with positive electric charge and mass strictly below the proton mass of 938.272 MeV, so it cannot be the proton itself;
2. a particle species with mass strictly below 469.136 MeV, which is half the proton mass.

Put simply, if the proton is unstable, something lighter must exist to carry away its charge, and something must exist that weighs less than half a proton.

## How it follows from the hypothesis
1. The hypothesis gives an open proton decay channel F with a positive rate. Only that channel is used; the survival limit is not needed.
2. The world's rules for any decay with a positive rate then give three facts about F:
   - charge is conserved, so the charges in F add up to 1;
   - F has at least 2 products;
   - the masses in F add up to less than 938.272.
3. The charges in F are integers that add up to 1, so at least one of them is positive. If none were, the sum would be at most 0 (lemma `exists_pos_of_sum_one`, proved by induction on multisets).
4. Masses are nonnegative, so any single product weighs no more than the total mass of F (`le_sum_of_mem`). The positively charged product therefore has mass below 938.272.
5. Because F has at least two products, it can be written as a, b plus a remainder whose total mass is nonnegative. The lighter of a and b then weighs at most half of F's total mass (`exists_le_half`). That is below 938.272 / 2 = 469.136.

## Why the hypothesis is needed
Take a world with only one species, the proton, and no decay channels. It meets every modelling assumption. Its only species has mass exactly 938.272, so neither part of the Result holds. Without a proton decay, nothing forces lighter particles to exist.

```lean
/-- Some positively charged species is lighter than the proton, and some species is
lighter than half the proton mass. -/
def Result (w : World) : Prop :=
  (∃ a, 0 < w.charge a ∧ w.mass a < 938.272) ∧ ∃ b, w.mass b < 469.136
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`: some species has positive charge and mass below 938.272, and some species has mass below 469.136. "So it cannot be the proton itself" just follows from the strict inequality, so it adds nothing. The plain-language line about "something lighter to carry away its charge" is informal but doesn't claim more than `Result`.
- **FROM_WILD fails.** The proof admits it uses only one thing from the hypothesis: some proton decay channel has a positive rate. It never uses the survival limit, and it never uses the baryon-number violation, which is the wild part of the claim. Everything after that comes from the modelling axioms `charge_cons`, `two_body`, `kinematic` and `mass_nonneg`. So the true statement behind the theorem is "if the proton has any allowed two-body decay, then lighter products exist." That's basic decay kinematics plus charge conservation and has nothing to do with grand unified theories (GUTs). If you swap in a baryon-conserving decay, or any other particle with mass M, the same proof goes through unchanged with M and M/2. The counterexample in "Why the hypothesis is needed" only shows that some decay must exist. It doesn't show that baryon violation matters. The hypothesis is decorative here: the theorem uses only its least interesting conjunct, and the result is just a special case of a general kinematic fact.
- **Physics.** The result is also weak. The model doesn't require the decay products to be distinct from the proton, but kinematics already rules out the proton appearing among its own products. The "lighter than M/2" part is just the pigeonhole principle applied to a two-body mass sum. Real proton decay physics, where the proton is the lightest baryon so any decay must break baryon number, runs the other way and isn't captured.
- **Novelty.** Textbook. Decays need lighter final states (energy conservation) and conserved charge; the standard example p → e⁺π⁰ has both products well under half the proton mass. One search ("proton decay kinematics requires lighter positively charged particle positron charge conservation lightest baryon"):
  - [Wikipedia: Proton decay](https://en.wikipedia.org/wiki/Proton_decay) says the proton is stable in the Standard Model because it is the lightest baryon, that charge and energy conservation would allow p → e⁺γ, and that GUT channels like p → e⁺π⁰ break baryon number.
  - Related: [DUSEL Theory White Paper](https://arxiv.org/pdf/0810.4551), [Big Think on proton decay searches](https://bigthink.com/hard-science/will-protons-last-forever-why-scientists-are-searching-for-signs-of-decay/).
- **Verdict:** not worth keeping.
