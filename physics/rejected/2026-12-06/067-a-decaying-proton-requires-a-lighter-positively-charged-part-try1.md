# A decaying proton requires a lighter positively charged particle

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [067-a-decaying-proton-requires-a-lighter-positively-charged-part-try1.lean](067-a-decaying-proton-requires-a-lighter-positively-charged-part-try1.lean)

## Result
In any World where the hypothesis holds, some particle species has positive electric charge and is strictly lighter than the proton. In other words, the proton cannot be the lightest positively charged particle.

## How it follows from the hypothesis
1. The hypothesis gives an open proton decay channel `F` with `0 < rate proton F`. The baryon-violating channel is the one used here.
2. Because this rate is positive, charge conservation applies: the charges of the decay products in `F` add up to the proton's charge, which is `1 > 0`.
3. A sum of integers that are all non-positive is non-positive. This is proved by induction on the multiset. So at least one product `x ∈ F` has `charge x > 0`.
4. All masses are nonnegative, so the mass of any one product is at most the total mass of the products. This is also proved by induction on the multiset.
5. The kinematic condition says the total mass of the products is less than the proton mass. So `mass x < mass proton`.

## Why the hypothesis is needed
Take a World with one species, the proton (mass 938.272, charge 1, baryon number 1), and no decay channels. It meets every modelling assumption. Its only positively charged species is the proton itself, which is not lighter than itself, so the Result fails. The modelling assumptions alone do not produce a lighter charged particle. You need the claim that the proton actually decays.

```lean
/-- Some positively charged species is strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, 0 < w.charge a ∧ w.mass a < w.mass w.proton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result says some species has positive charge and is strictly lighter than the proton. The English claim says the same thing ("the proton cannot be the lightest positively charged particle") and nothing more. The heading "A decaying proton requires a lighter positively charged particle" is also accurate.
- **FROM_WILD ,  the wild part is never used:** The wild content of the hypothesis is that baryon number is violated. The proof never uses it. Step 1 picks out the baryon-violating channel, but the baryon inequality is thrown away. The proof only needs some proton channel with a positive rate. After that, charge conservation, the kinematic condition and nonnegative masses do all the work. Both are modelling assumptions built into `World`.
- **FROM_WILD ,  the conclusion is generic:** The same argument works for any particle with positive charge that decays, so it says nothing particular about proton decay or grand unified theories. The "Why the hypothesis is needed" counterexample only shows that you need the proton to decay at all. That is the trivial, instantiated use the rubric excludes. Also, the survival conjunct (which follows from a positive width) is never used.
- **NOVELTY ,  textbook physics:** In a decay, the products' charges must sum to +1, and energy conservation means a decaying particle needs lighter products. That is why proton decay must produce a positron or another positively charged particle lighter than the proton. It is the same reasoning that makes the electron stable, as the lightest charged particle. Wikipedia's proton decay article states this directly.
- **Verdict:** Not worth keeping. The result is trivially true from the modelling assumptions and well known.

Search: "charge conservation proton decay must produce lighter positively charged particle positron electron stable lightest charged particle".

Sources:
- [Proton decay – Wikipedia](https://en.wikipedia.org/wiki/Proton_decay)
- [Big Think – Will protons last forever?](https://bigthink.com/hard-science/will-protons-last-forever-why-scientists-are-searching-for-signs-of-decay/)
- [DUSEL Theory White Paper (arXiv:0810.4551)](https://arxiv.org/pdf/0810.4551)
