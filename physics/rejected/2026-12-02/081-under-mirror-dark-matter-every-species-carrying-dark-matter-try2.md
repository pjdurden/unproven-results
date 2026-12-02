# Under mirror dark matter, every species carrying dark matter is neutral to all visible forces, and the dark mass density lies between the lightest and heaviest visible masses times the dark number density

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [081-under-mirror-dark-matter-every-species-carrying-dark-matter-try2.lean](081-under-mirror-dark-matter-every-species-carrying-dark-matter-try2.lean)

## Result
Take any world where the mirror hypothesis holds. Three things follow.

1. **No visible charge.** Every non-ordinary species with nonzero abundance couples with strength zero to every ordinary force. So the dark matter has no millicharged or weakly charged component.
2. **Only visible masses.** Every such species has exactly the mass of some ordinary species. Dark-matter particles cannot have a new mass scale; a heavy WIMP-like particle is ruled out, for example.
3. **Mass-density bracket.** Read `abundance` as number density. Let ρ = Σ abundance(q)·mass(q) over dark species q be the dark mass density, and n_DM = dmDensity. Then

   n_DM · (lightest visible mass) ≤ ρ ≤ n_DM · (heaviest visible mass).

The hypothesis says nothing directly about dark species that are not twins. The key step is that the abundance budget forces every such species to have zero abundance. Only then do the twins' properties carry over to the dark matter that actually exists.

## How it follows from the hypothesis
1. Unpack the hypothesis into the twin map σ, the force map τ and their properties. Let D be the set of non-ordinary species and I = σ(ordinary).
2. I ⊆ D, because each twin is non-ordinary.
3. σ is injective on the ordinary species. So Σ_{I} abundance = Σ_{ordinary} abundance(σ p), and the hypothesis says this equals dmDensity.
4. `dm_def` says dmDensity = Σ_{D} abundance. Split D into I and D \ I (`Finset.sum_sdiff`). This gives Σ_{D \ I} abundance = 0.
5. Abundances are nonnegative, so every species in D \ I has abundance zero. Therefore any dark species with positive abundance is σ p for some ordinary p.
6. That twin has the mass of p, and its charge under every ordinary force is zero. This proves parts 1 and 2.
7. For each dark q, compare abundance(q)·mass(q) with abundance(q)·m_min and abundance(q)·m_max. If abundance(q) = 0, both sides are zero. Otherwise step 6 gives mass(q) = mass(p) with p ordinary, and m_min ≤ mass(p) ≤ m_max (`inf'_le`, `le_sup'`).
8. Sum over D and factor out the constant (`sum_mul`). Using `dm_def`, this gives the two-sided bound on ρ.

## Why the hypothesis is needed
Without the mirror hypothesis, dark matter can be any extra species with any charges. Take species {0, 1} with 0 ordinary, and force {0}. Give every species charge 1 under force 0, and let all the dark matter sit in species 1. That species then has positive abundance and a nonzero visible charge, so part 1 fails.

The mirror hypothesis does two jobs. The abundance-sum equation, together with σ being injective, kills every dark species that is not a twin. The blindness and equal-mass clauses then apply to everything that remains.

```lean
/-- Mass density carried by the non-ordinary (dark) species. -/
def darkMassDensity (w : World) : ℝ :=
  ∑ q ∈ w.species \ w.ordinary, w.abundance q * w.mass q

def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      (∀ f ∈ w.ordinaryForces, w.charge q f = 0) ∧
      ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
  w.dmDensity * w.ordinary.inf' w.ordinary_nonempty w.mass ≤ darkMassDensity w ∧
  darkMassDensity w ≤ w.dmDensity * w.ordinary.sup' w.ordinary_nonempty w.mass
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The English matches Result.
- Part 1 says "nonzero abundance" where Result says `0 < abundance`. Abundances are nonnegative, so the two are the same.
- The mass bracket is exactly the `inf'` / `sup'` sandwich.
- Calling `abundance` a "number density" changes the reading of the World docstring ("cosmological density") but not the mathematics.
- Two phrases go a little beyond the formal statement as physics glosses: "no millicharged component" and "heavy WIMP ruled out." Both still follow inside the model.

**FROM_WILD.** The result restates the hypothesis's own clauses.
- The Hypothesis directly says twins are blind to ordinary forces, have equal masses, and make up all of dmDensity.
- The only step with any content is bookkeeping: the non-twin dark species have zero total abundance (dm_def plus `sum_sdiff` plus nonnegativity), so each has zero abundance.
- After that, parts 1 and 2 are clauses of the hypothesis read back. Part 3 is a trivial min/max bound on a weighted sum.
- Nothing depends on mirror physics. The same argument works for any hypothesis of the form "DM = image of an injective map whose image has properties P." That is the modelling assumptions doing the work, not the wild idea.

**The model contradicts the literature it cites.**
- **Charge.** In Foot's mirror dark matter, the main phenomenology comes from photon–mirror-photon kinetic mixing (ε ~ 10⁻⁹). Through it, mirror-charged particles act as millicharged ("nanocharged") particles to ordinary photons. The Lean hypothesis sets `charge (σ p) f = 0` exactly, which rules out kinetic mixing. So the headline "dark matter has no millicharged component" holds only in the toy model and contradicts the physics of the cited program.
- **Mass.** Equal masses hold only if mirror parity is unbroken. Berezhiani's asymmetric mirror models break this.
- **Neutron oscillation.** The "If true" consequence named in the hypothesis plays no role in the result.

**NOVELTY.** "Mirror particles have the same masses as their partners and do not feel ordinary forces" is the definition of exact mirror symmetry. Mirror DM made of mirror H/He with masses equal to ordinary ones is textbook material. The bracket adds nothing physical.

**Verdict.** Discard. It is a tautological unpacking of definitions, and its main physical claim is false for the actual mirror-DM program.

Search: "mirror dark matter kinetic mixing millicharge Foot mirror particles same mass as ordinary."

Sources:
- [Foot review, arXiv:1401.3965](https://arxiv.org/abs/1401.3965v2)
- [Foot, arXiv:1208.6022](https://arxiv.org/abs/1208.6022)
- [Berezhiani & Lepidi, "Cosmological bounds on the millicharges of mirror particles", arXiv:0810.1317](https://arxiv.org/pdf/0810.1317)
- [Foot, arXiv:1211.1500](https://arxiv.org/pdf/1211.1500)
- [Cosmology with Mirror Dark Matter, arXiv:1102.5530](https://arxiv.org/pdf/1102.5530)
