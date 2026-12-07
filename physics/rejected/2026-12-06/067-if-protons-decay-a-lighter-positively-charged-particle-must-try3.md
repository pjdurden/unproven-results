# If protons decay, a lighter positively charged particle must be absolutely stable

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [067-if-protons-decay-a-lighter-positively-charged-particle-must-try3.lean](067-if-protons-decay-a-lighter-positively-charged-particle-must-try3.lean)

## Result
In any world where the proton decays, there is a species that is lighter than the proton, has positive electric charge, and never decays: its survival probability is exactly 1 at every time. So even if protons decay, not all charged matter is temporary. Positive charge always ends up on some lighter particle that lives forever. In the real world that particle is the positron.

## How it follows from the hypothesis
1. **Lemma.** Suppose a species `a` has positive charge and a decay channel `F` with positive rate. Then `F` contains a product `b` with positive charge that is strictly lighter than `a`.
   - The charge of `b`: charge is conserved, so the product charges sum to `charge a > 0`. If every product had charge ≤ 0, the sum would be ≤ 0. So some product is positive.
   - The mass of `b`: all masses are nonnegative, so each product weighs no more than the total product mass. The decay is kinematically allowed, so that total is below `mass a`.
2. The hypothesis gives a baryon-violating proton channel with positive rate. The proton has charge 1, so the lemma gives a positively charged species lighter than the proton.
3. So the finite set S of species that are positively charged and lighter than the proton is nonempty. Pick an `s` in S of minimal mass.
4. Suppose `s` had a channel with positive rate. The lemma would give a positively charged product lighter than `s`. That product would also be lighter than the proton, so it would be in S and lighter than the minimum. Contradiction. So every decay rate of `s` is 0.
5. So the width of `s` is 0, and its survival probability `exp(-(0·t))` equals 1 at every time `t`.

## Why the hypothesis is needed
Take a world whose only species is the proton, with no decay channels. It satisfies every modelling assumption, but nothing is lighter than the proton, so Result fails. The argument needs proton decay to create the first light charged product. After that, charge conservation, the mass bound and finiteness force a chain of positively charged states that has to stop at a particle that is stable forever.

```lean
/-- Some species lighter than the proton has positive electric charge and never decays:
its survival probability is 1 at all times. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.n, w.mass s < w.mass w.proton ∧ 0 < w.charge s ∧ ∀ t : ℝ, survival w s t = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline claim and the "## Result" paragraph say what `Result` says: some species is lighter than the proton, has positive charge, and has survival probability 1 at every time. "In the real world that particle is the positron" is commentary, not part of the formal claim. "Positive charge always ends up on some lighter particle" is loose wording, but it doesn't claim more than `Result` does.
- **From the wild part: no.** The proof uses only one fact from the hypothesis: the proton has *some* decay channel with positive rate. Baryon-number violation, the wild part, is never used. Any proton decay would do, even one that conserves baryon number. The first half of the hypothesis (survival tends to 0) already gives a positive width, which gives such a channel, so the baryon clause adds nothing. Everything else comes from the modelling assumptions: charge conservation, the kinematic mass bound, nonnegative masses and finitely many species. With those, a minimal-mass positively charged state can't decay. That is a well-ordering argument, a standard fact. The hypothesis only supplies one charged state lighter than the proton, so its role is to make the set nonempty.
- **Physics: known.** This is the textbook argument that the electron and positron are stable: the lightest charged particle has nowhere to put its charge. It also has nothing to do with proton decay. Real-world positron stability holds whether or not protons decay. Borexino tests it directly by searching for charge-violating electron decay.
- **Searches:** "lightest charged particle is stable charge conservation electron stability proton decay positron". Sources:
  - [Strassler: most particles decay yet some don't](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/)
  - [Physics Today: how long does an electron live](https://physicstoday.aip.org/news/how-long-does-an-electron-live)
  - [Borexino test of charge conservation (arXiv:1509.01223)](https://arxiv.org/pdf/1509.01223)
  - [PhysicsForums: do electrons/positrons decay](https://www.physicsforums.com/threads/do-electrons-positrons-decay.617778/)
- **Verdict:** Not worth keeping.
