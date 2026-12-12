# Proton decay implies an eternally stable charged particle lighter than the proton

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [067-proton-decay-implies-an-eternally-stable-charged-particle-li-try3.lean](067-proton-decay-implies-an-eternally-stable-charged-particle-li-try3.lean)

## Result
Take any world in which the proton decays through a channel that violates baryon number. That world must contain a second particle species with three properties:
1. it is lighter than the proton;
2. it has nonzero electric charge;
3. it is absolutely stable: its survival probability equals 1 at every time.

So even if every proton decays, charged matter cannot disappear completely. A stable charged particle lighter than the proton, playing the role of the positron or electron, has to exist and has to last forever.

## How it follows from the hypothesis
1. The hypothesis gives an open proton decay channel F with positive rate.
2. Lemma `charged_product`: if a species with nonzero charge decays through a channel, charge conservation forces at least one product with nonzero charge. The reason is that if every product had charge 0, the total charge of the products would be 0, not the parent's charge. The proton has charge 1, so F contains a charged product b.
3. Lemma `product_lighter`: every product of a decay is strictly lighter than its parent. Write F = b ::ₘ G. The other products have nonnegative masses, and the kinematic condition says the masses of the products add up to less than the parent's mass. So b is lighter than the proton.
4. Let S be the finite set of charged species lighter than the proton. By step 3 it contains b, so it is nonempty. Pick an element m of S with the smallest mass.
5. Suppose m had a channel with positive rate. By step 2 that channel would contain a charged product c. By step 3, c would be lighter than m, and therefore lighter than the proton. Then c would be in S and lighter than m, which contradicts the choice of m. So every decay rate of m is 0.
6. So the width of m is 0, and its survival probability is exp(0) = 1 at every time. Since m is lighter than the proton, it is not the proton.

## Why the hypothesis is needed
The modelling assumptions alone do not force any light species to exist. The world `lone` has a single species, a stable proton, and no channels. It meets every modelling assumption. Result fails there because no species is lighter than the proton. The proof uses the hypothesis to get a decaying proton, and that decay is what forces a charged particle lighter than the proton to exist. Charge conservation together with the descent in mass then forces some such particle to be stable. The argument uses the open, baryon-violating channel from the hypothesis. It does not use the separate survival-limit clause.

```lean
/-- In this world some species, distinct from and lighter than the proton, carries nonzero
electric charge and never decays: its survival probability is 1 at every time. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.n, s ≠ w.proton ∧ w.mass s < w.mass w.proton ∧ w.charge s ≠ 0 ∧
    ∀ t : ℝ, survival w s t = 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The numbered statement (1–3) matches `Result`: some species other than the proton is lighter than it, has nonzero charge, and has survival probability 1 at all times. But the English also says "charged matter cannot disappear completely" and calls the species "the positron or electron". `Result` only says such a species *exists* with zero width. It says nothing about how many particles of that species are present, so the "matter cannot disappear" line claims more than `Result` does. The second part is interpretation. Since I'm unsure, the answer is NO.
- **FROM_WILD:** The proof uses the hypothesis only to get one decay channel of a charged species with positive rate. The English itself admits the baryon-violation clause (the wild part) and the survival-limit clause are never used. Any world with *any* unstable charged particle gives the same result. It follows from the modelling assumptions alone: charge conservation, the kinematic condition (products lighter than the parent), nonnegative masses and a finite set of species. Take the lightest charged species below the decaying particle; it can't decay, because any decay would need an even lighter charged product. That is the textbook reason the electron is stable. Baryon-number violation adds nothing, so the hypothesis is only a trigger. The `lone` counterexample only shows that you need *some* decaying charged particle, not proton decay specifically.
- **NOVELTY:** This is the standard argument that the lightest charged particle is stable by charge conservation. It is the usual explanation for why the electron and positron are stable, and Borexino tested it by looking for e → νγ. Search: "electron stable lightest charged particle charge conservation proton decay positron stable". Sources: [Strassler, "Most particles decay, yet some don't"](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/), [APS Physics, Borexino electron-decay limit](https://physics.aps.org/articles/v8/s138), [Physics Today, "How long does an electron live"](https://physicstoday.aip.org/news/how-long-does-an-electron-live), [Physics Forums thread](https://www.physicsforums.com/threads/do-electrons-positrons-decay.617778/), [Vice, Borexino coverage](https://www.vice.com/en/article/new-measurements-confirm-that-electrons-will-outlive-god/).
- **Verdict:** Not worth keeping. It's a well-known consequence of charge conservation and kinematics, attached to the proton-decay hypothesis without using the wild part.
