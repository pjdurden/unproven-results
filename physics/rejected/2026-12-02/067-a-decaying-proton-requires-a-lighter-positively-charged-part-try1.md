# A decaying proton requires a lighter positively charged particle

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [067-a-decaying-proton-requires-a-lighter-positively-charged-part-try1.lean](067-a-decaying-proton-requires-a-lighter-positively-charged-part-try1.lean)

## Result
If the proton decays, the world must contain a positively charged species lighter than the proton (mass below 938.272 MeV). That species is automatically different from the proton. So the proton cannot be the lightest positively charged particle. Electric charge conservation then has an open exit for the proton's charge, as the positron provides in the real world. The converse also holds: if the proton were the lightest positively charged state, no allowed decay could carry away its charge.

## How it follows from the hypothesis
1. The hypothesis gives a decay channel `F` with `0 < rate proton F`. Proton decay is the wild content; the channel is the one that violates baryon number.
2. Charge conservation for that channel says the charges in `F` add up to the proton's charge, which is 1.
3. A multiset of integers with positive sum has a positive member (lemma `exists_pos_of_sum_pos`, proved by multiset induction). So some product `b ∈ F` has `0 < charge b`.
4. Every mass is nonnegative, so each product's mass is at most the total mass of the products (lemmas `sum_nonneg'` and `le_sum_of_mem`). In particular `mass b ≤ (F.map mass).sum`.
5. The kinematic condition gives `(F.map mass).sum < mass proton = 938.272`. Combining this with step 4 gives `mass b < 938.272`.

## Why the hypothesis is needed
Take a world with a single species, the proton, and no decay channels. Every modelling assumption holds, but the only positively charged species has exactly 938.272 MeV, so no lighter one exists and the Result fails. In that world the proton is stable. The Result depends on the proton actually decaying.

```lean
/-- Some positively charged species is strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.n, 0 < w.charge b ∧ w.mass b < 938.272
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The core English sentence matches `Result`: some species b has `0 < charge b` and `mass b < 938.272`. The writeup goes further than that, though. It claims "the converse also holds," but what it then states is the contrapositive (if the proton is the lightest positively charged state, it cannot decay). That is logically the same claim, not a converse, and nothing in Lean states or proves a converse. It also says "the proton cannot be the lightest positively charged particle" and "electric charge conservation then has an open exit," which go beyond what `Result` says. I'm unsure here, so I answer NO.
- **FROM_WILD:** The proof uses only one thing from the hypothesis: some proton channel F has `0 < rate proton F`. It never uses the baryon-violation clause or the survival→0 clause. The steps that do the work are all modelling assumptions: `charge_cons`, `kinematic`, `mass_nonneg` and `proton_charge`. So any proton decay at all gives the Result, including one that conserves baryon number. The wild content (baryon violation) plays no part. The "why the hypothesis is needed" counterexample only shows that *some* decay is needed, not that *baryon-violating* decay is. What's left is plain energy and charge conservation: a particle that decays and conserves charge needs a lighter product carrying positive charge.
- **NOVELTY:** This is the textbook argument for why the lightest charged particle (the electron) is stable: no lighter particle carries its charge, so energy plus charge conservation forbid decay. It's also standard that lighter positive states (e⁺, μ⁺, π⁺) exist, so charge doesn't protect the proton; only baryon number does. Wikipedia's proton decay page and Ethan Siegel's Big Think piece both state this. Search: "proton decay requires lighter positively charged particle charge conservation lightest charged particle stable".
- **Verdict:** Not worth keeping. The result is trivial, it rests on the modelling assumptions rather than the wild hypothesis, and it's textbook-known.

Sources:
- [Proton decay – Wikipedia](https://en.wikipedia.com/wiki/Proton_decay)
- [Is the proton stable or unstable? – Big Think](https://bigthink.com/starts-with-a-bang/proton-stable-or-unstable/)
- [Big Bang and Heavy Particles (hep-ph/0411283)](https://arxiv.org/pdf/hep-ph/0411283)
- [Bled 2007 proceedings (0711.4681)](https://arxiv.org/pdf/0711.4681)
