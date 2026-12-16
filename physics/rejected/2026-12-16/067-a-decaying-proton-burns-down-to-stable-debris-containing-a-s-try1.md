# A decaying proton burns down to stable debris containing a stable positive particle lighter than itself

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [067-a-decaying-proton-burns-down-to-stable-debris-containing-a-s-try1.lean](067-a-decaying-proton-burns-down-to-stable-debris-containing-a-s-try1.lean)

## Result

Call a species stable if its total decay width is zero. A cascade starts from a single proton and repeatedly replaces one particle by the products of one of its open decay channels. Debris is any collection of stable particles that a cascade can end in. If protons decay, then:

1. **Debris exists.** Some finite cascade turns the proton entirely into stable particles. It can be chosen so that either the debris has total baryon number different from 1, or some species lighter than the proton also has a baryon-violating decay. So the violation is either permanently recorded in the ashes, or it is not peculiar to the proton.
2. **Every possible debris is constrained.** Whatever route the cascade takes, the debris:
   - contains no proton,
   - has total charge exactly 1,
   - contains an absolutely stable, positively charged particle lighter than 938.272 MeV,
   - contains an absolutely stable particle lighter than 469.136 MeV, half the proton mass.

Matter is therefore not erased completely. Proton decay requires a lighter, permanent carrier of positive charge. In the real world the positron would fill this role, but here its existence is deduced, not assumed.

## How it follows from the hypothesis

1. If the proton's width were zero, its survival probability would equal 1 at all times. The hypothesis says it tends to 0, so the proton is unstable (`proton_unstable`).
2. Any species with nonzero width has an open channel (`open_channel`). Masses are nonnegative and decays are kinematically allowed, so every product is strictly lighter than its parent (`mem_le_sum`).
3. Every species burns to stable particles (`burn_one`). Otherwise take the lightest species that does not. It is unstable, so it has an open channel. Its products are lighter, so each burns to stable particles, and running these cascades side by side (`reach_add`, `burn_many`) gives a contradiction.
4. Each cascade step preserves total charge, strictly lowers total mass, and raises the number of particles by at least one (`step_inv`, `reach_inv`).
5. The proton is unstable, so debris cannot be the original proton and at least one step has occurred. Debris thus has charge 1, total mass below 938.272 MeV, and at least two particles.
6. A collection with positive total charge has a positively charged member, and that member weighs no more than the total. At least two particles sharing less than 938.272 MeV must include one below 469.136 MeV.
7. For the baryon claim, start with the baryon-violating channel supplied by the hypothesis and burn its products. All later decays are of species lighter than the proton. If they all conserve baryon number, the mismatch survives into the debris. If not, a lighter species violates baryon number (`baryon_inv`).

## Why the hypothesis is needed

In the world `exWorld 0` the proton has zero decay width. The single proton is then already debris, and it contains a proton, so Result fails. This is `needs`. Both halves of the hypothesis are used: eventual decay gives the constraints on all debris, and baryon violation gives the dichotomy in part 1.

```lean
/-- One decay: a single particle `a` is replaced by the products `F` of an open channel,
while the spectators `R` are untouched. -/
def Step (w : World) (S T : Multiset (Fin w.n)) : Prop :=
  ∃ (a : Fin w.n) (F R : Multiset (Fin w.n)), 0 < w.rate a F ∧ S = a ::ₘ R ∧ T = F + R

/-- A species is stable if its total decay width vanishes. -/
def Stable (w : World) (a : Fin w.n) : Prop := width w a = 0

/-- A collection of stable particles in which a decay cascade of one proton can end. -/
def Debris (w : World) (S : Multiset (Fin w.n)) : Prop :=
  Relation.ReflTransGen (Step w) ({w.proton} : Multiset (Fin w.n)) S ∧ ∀ x ∈ S, Stable w x

/-- Species `a` has an open decay channel that changes baryon number. -/
def Violates (w : World) (a : Fin w.n) : Prop :=
  ∃ F : Multiset (Fin w.n), 0 < w.rate a F ∧ (F.map w.baryon).sum ≠ w.baryon a

/-- The proton can burn to stable debris, with the baryon violation either recorded in the
debris or shared by a lighter species; and every possible debris is free of protons, has
charge one, contains a stable positive particle lighter than the proton, and contains a
stable particle lighter than half the proton. -/
def Result (w : World) : Prop :=
  (∃ S : Multiset (Fin w.n), Debris w S ∧
    ((S.map w.baryon).sum ≠ 1 ∨ ∃ b, w.mass b < w.mass w.proton ∧ Violates w b)) ∧
  ∀ S : Multiset (Fin w.n), Debris w S →
    w.proton ∉ S ∧
    (S.map w.charge).sum = 1 ∧
    (∃ x ∈ S, 0 < w.charge x ∧ w.mass x < 938.272) ∧
    (∃ y ∈ S, w.mass y < 469.136)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The numbered claims track `Result` clause by clause:
- Some debris exists, with the dichotomy "total baryon number ≠ 1, or a lighter species has a baryon-violating channel".
- Every debris has no proton and total charge 1, and contains a stable positive species below 938.272 MeV and a stable species below 469.136 MeV.

Some of the surrounding prose is looser than the Lean:
- "Permanently recorded in the ashes" holds only for the one debris shown to exist, not for every debris.
- "Permanent carrier" and "matter is not erased" are glosses on zero width plus charge conservation.
- The title leaves out the dichotomy.

I do not count these as overclaims.

**FROM_WILD.** The hypothesis is formally needed, since `Result` fails in `exWorld 0`. But it does very little work.
- **Part 2 never uses baryon violation.** It uses only "proton width ≠ 0". The same proof works for any unstable particle of charge +1, such as a μ+, π+ or W+, with its own mass in place of 938.272. Nothing about it is specific to protons or grand unified theories. It would also hold in a world where the proton decayed while conserving baryon number.
- **The content comes from the modelling assumptions.** `charge_cons`, `kinematic`, `two_body`, `mass_nonneg` and finitely many species give termination, charge 1, decreasing mass and at least two bodies. Even with a stable proton, every debris has charge 1 and contains a stable positive species no heavier than the proton. The hypothesis only upgrades "no heavier" to "strictly lighter" and excludes the trivial one-proton debris.
- **The 469.136 MeV bound is pigeonhole.** At least two particles share less than 938.272 MeV.
- **"No proton in the debris" is immediate.** Debris is stable by definition, and the proton is unstable by hypothesis.
- **The baryon dichotomy is close to a restatement.** It takes the violating channel given by the hypothesis and notes that the mismatch persists unless a later decay also violates baryon number. That is bookkeeping for an additive charge.
- **The wild consequence is absent.** Nothing is derived about stars, planets or white dwarfs evaporating, or about lifetimes.

**NOVELTY.** The physics core is textbook material: decay products are lighter, charge is conserved, and so the lightest charged particle is stable. I did not find this exact packaged theorem (cascade, debris, dichotomy, half-mass bound) or a Lean version of it. It is a routine corollary of the known argument, so I mark it KNOWN. I relied on search-result summaries and did not open the pages in full.

Searches:
1. Lightest charged particle stable by charge conservation, with proton decay to a positron. The results state that the electron is stable because everything lighter is neutral, and that charge conservation allows the proton to decay to lighter positive particles.
   - https://physicstoday.aip.org/news/how-long-does-an-electron-live
   - https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/
   - https://arxiv.org/pdf/1509.01223 (Borexino test of charge conservation)
   - https://arxiv.org/pdf/1205.4882
2. Proton decay products, charge conservation and cascades. The results state that the products must be lighter, with charges summing to +1, and give p → e+π0 as the standard example. None stated the cascade version.
   - https://en.wikipedia.com/wiki/Proton_decay
   - https://bigthink.com/hard-science/will-protons-last-forever-why-scientists-are-searching-for-signs-of-decay/
3. Lean or other formal proof of decay cascades ending in stable particles. No formalization was found. I did not search Mathlib, PhysLean or the Lean Zulip directly.

**Verdict: not worth keeping.** It is a correct, general lemma about unstable charged particles, applied to the proton.
