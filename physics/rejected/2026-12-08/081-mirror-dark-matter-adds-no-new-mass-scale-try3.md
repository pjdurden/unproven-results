# Mirror dark matter adds no new mass scale

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [081-mirror-dark-matter-adds-no-new-mass-scale-try3.lean](081-mirror-dark-matter-adds-no-new-mass-scale-try3.lean)

## Result

Suppose the mirror hypothesis holds. Then every dark species with a nonzero cosmological abundance has exactly the mass of some visible species.

In other words, the masses found in the populated dark sector all come from the visible particle spectrum. The dark matter cannot be a particle of any new mass, such as a WIMP at an arbitrary weak scale, unless that mass already belongs to a visible particle. So any direct measurement of a dark matter particle mass that matches no known particle would falsify the hypothesis. This does not follow from the fact that each mirror twin has its partner's mass, taken alone. That fact still allows extra dark species of any mass. What excludes them is an accounting argument that uses three clauses together: twin injectivity, the twin abundance sum, and the definition of the dark matter density.

## How it follows from the hypothesis

1. Take the twin map σ. It is injective on the visible species, sends each one to a non-ordinary species, keeps masses equal, and the twin abundances add up to the dark matter density.
2. Assume a dark species q with positive abundance whose mass differs from every visible mass. Then q is not the twin of any visible particle, so q lies outside the image σ(ordinary).
3. Because σ is injective, the sum of abundances over the image σ(ordinary) equals the sum of abundance(σ p) over the visible species p. By the hypothesis, that sum is the dark matter density.
4. The set {q} ∪ σ(ordinary) sits inside the dark species. Abundances are nonnegative, so abundance(q) + dmDensity is at most the sum of abundances over all dark species.
5. By the definition of dmDensity, that sum over all dark species is dmDensity itself. So abundance(q) ≤ 0, which contradicts its positivity.

## Why the hypothesis is needed

Take a world with species {0, 1}, where species 0 is visible, and set mass(p) = p. Species 1 carries all the dark matter, with abundance 1. That dark species has mass 1, but the only visible mass is 0, so Result fails. Without the hypothesis, dark matter can sit at any mass at all.

```lean
/-- Every populated dark species has the same mass as some visible species:
the dark matter mass spectrum is contained in the visible one. -/
def Result (w : World) : Prop :=
  ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    ∃ p ∈ w.ordinary, w.mass q = w.mass p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core English sentence says the same thing as `Result`: every non-ordinary species with positive abundance has the mass of some ordinary species. The English adds glosses that go beyond it:
  - "No new mass scale."
  - "Any measured DM mass matching no known particle falsifies it." In the real theory, mirror dark matter sits in bound states (mirror atoms and ions). Those masses also match ordinary bound states, so the gloss is roughly right, but `Result` is about single species labels, not measured bound-state masses.
  
  These are commentary, not a different theorem, so I'm giving it a borderline YES.
- **FROM_WILD.** The proof leans on two things:
  - **Equal-mass twins.** This is part of the definition, put in by hand.
  - **"The twins' abundance sum is all of the dark matter."** This is a bookkeeping clause. With injectivity, nonnegative abundances and `dm_def`, it forces every non-twin dark species to have zero abundance.
  
  So `Result` just says "DM = twins, and twins have visible masses, so DM masses are visible masses." It is a restatement of the hypothesis's own clauses joined by a trivial finite-sum argument. The physical content (unbroken mirror parity, separate mirror forces, neutron–mirror-neutron mixing) plays no part. The `τ` and charge clauses are never used. The English section on "why the hypothesis is needed" admits that the accounting step does all the work.
- **NOVELTY.** In the exact-parity mirror model, mirror particles have the same masses as their ordinary partners. If mirror matter is all the dark matter, the dark spectrum is the ordinary spectrum (mirror H, He and heavier nuclei). This has been standard since Foot's and Berezhiani's papers. Foot also notes broken-parity variants with different mirror masses, which would break this "prediction." I ran one standard search and found nothing beyond the known model; this conclusion is already the textbook picture.
- **Verdict:** not worth keeping.

Sources:
- [Foot, Seven (and a half) reasons to believe in Mirror Matter, astro-ph/0102294](https://arxiv.org/abs/astro-ph/0102294)
- [Foot, Mirror dark matter: Cosmology, galaxy structure and direct detection, arXiv:1401.3965](https://arxiv.org/abs/1401.3965v2)
- [Okun, Mirror particles and mirror matter: 50 years of speculation and search, hep-ph/0606202](https://arxiv.org/pdf/hep-ph/0606202)
- [Foot, hep-ph/0507294](https://ar5iv.arxiv.org/html/hep-ph/0507294)
- [Foot, Implications of DAMA/NaI and CDMS for mirror matter-type dark matter, astro-ph/0510705](https://arxiv.org/pdf/astro-ph/0510705)
- [astro-ph/0407623](https://web3.arxiv.org/pdf/astro-ph/0407623)
