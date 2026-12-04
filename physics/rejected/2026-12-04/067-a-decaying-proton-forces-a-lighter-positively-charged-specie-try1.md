# A decaying proton forces a lighter positively charged species

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [067-a-decaying-proton-forces-a-lighter-positively-charged-specie-try1.lean](067-a-decaying-proton-forces-a-lighter-positively-charged-specie-try1.lean)

## Result
In any World where protons decay through a baryon-number-violating channel, there is a particle species with positive electric charge whose mass is strictly smaller than the proton's mass. So the proton cannot be the lightest positively charged particle in the theory.

This matters because one standard explanation for proton stability is that the proton is the lightest particle carrying its conserved quantum numbers. The hypothesis removes baryon-number conservation but keeps charge conservation. Charge conservation alone then forces a lighter positive carrier of the proton's charge, such as the positron in p → e⁺π⁰. Without such a particle, the proton would stay stable even though baryon number is violated.

## How it follows from the hypothesis
1. By the Hypothesis, there is a channel F with `0 < rate proton F`. Only this open channel is used.
2. Charge conservation for that channel gives `(F.map charge).sum = charge proton = 1`.
3. Lemma `exists_pos_of_sum_pos`: a multiset of integers with positive sum has a positive element. The proof is by multiset induction: if the head is not positive, the tail sum is positive. So some product `a ∈ F` has `0 < charge a`.
4. Lemma `mass_le`: every mass is nonnegative, so one product's mass is at most the total mass of the products. The proof splits off `a` with `Multiset.exists_cons_of_mem` and bounds the rest with `Multiset.sum_nonneg`.
5. The kinematic condition gives `(F.map mass).sum < mass proton`. Chaining this with step 4 gives `mass a < mass proton`.

## Why the hypothesis is needed
Take a World with one species, the proton (charge 1, mass 938.272), and no decay channels. It meets every modelling assumption. Its only positively charged species is the proton, and no species is lighter than the proton, so the Result fails. That is the `needs` theorem. The Result therefore depends on the proton actually decaying. The converse does not hold: a World can contain a light positron and still have a stable proton.

```lean
/-- Some species carries positive electric charge and is strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, 0 < w.charge a ∧ w.mass a < w.mass w.proton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The main English statement matches `Result`: some species has positive charge and is strictly lighter than the proton. One sentence in the motivation goes a bit further than the Lean. "A lighter positive carrier of the proton's charge" suggests charge +1, but `Result` only gives charge > 0. That is a small wording issue, not a real mismatch.
- **FROM_WILD:** The wild part of the hypothesis is baryon-number violation (`(F.map baryon).sum ≠ baryon proton`). The proof never uses it. It also never uses the survival-probability limit. All it needs is that the proton has at least one open decay channel, plus the assumptions built into `World`:
  - `charge_cons`: the decay products' charges sum to the proton's charge.
  - `kinematic`: the products' total mass is less than the proton's mass.
  - `mass_nonneg`: masses are never negative.

  So the result is really "a particle that can decay under charge conservation and kinematic limits has a lighter product with positive charge." That holds for any unstable positive particle, and the baryon clause is just decoration. The argument is also elementary: a positive sum has a positive term, and one nonnegative part is at most the whole. The `needs` counterexample only shows that the proton must decay. It doesn't show that baryon violation matters. If you deleted the baryon clause, the same proof would still go through.
- **NOVELTY:** This is textbook material. The standard argument for why stable particles are stable is that a particle can't decay if it is the lightest one carrying a conserved quantum number. For charge, that is why the electron is stable. Standard discussions of proton decay say that charge and energy conservation already allow p → e⁺γ or p → e⁺π⁰, and only baryon number forbids them. So "if the proton decays, a lighter positively charged particle must exist" is the trivial converse of what everyone already says.
- **Verdict:** Don't keep it. It doesn't depend on the wild part, and it's well known.

Sources:
- [Proton decay – Wikipedia](https://en.wikipedia.com/wiki/Proton_decay)
- [HyperPhysics: Conservation of Baryon Number](https://hyperphysics.phy-astr.gsu.edu/hbase/Astro/wcbar.html)
- [Big Think: Is the proton stable or unstable?](https://bigthink.com/starts-with-a-bang/proton-stable-or-unstable/)
- [DUSEL Theory White Paper (arXiv:0810.4551)](https://arxiv.org/pdf/0810.4551)
