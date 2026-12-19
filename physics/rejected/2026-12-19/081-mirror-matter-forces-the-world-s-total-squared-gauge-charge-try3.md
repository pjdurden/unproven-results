# Mirror matter forces the world's total squared gauge charge to be at least twice the visible sector's

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [081-mirror-matter-forces-the-world-s-total-squared-gauge-charge-try3.lean](081-mirror-matter-forces-the-world-s-total-squared-gauge-charge-try3.lean)

## Result

Define the squared-charge content of a set of species and forces as the sum of `charge(p, f)^2` over all pairs. For abelian forces this is the quantity that sets one-loop vacuum polarization, so it controls how fast the couplings run. If mirror matter exists as hypothesised, the squared-charge content of the whole world, summed over every species and every force, is at least twice that of the visible sector alone. Visible means ordinary species with ordinary forces.

So the visible gauge structure cannot be the only charged structure in nature. Whatever charge the Standard-Model sector carries appears a second time, in full. That second copy sits in a block of species and forces that is disjoint from the visible block. The bound is sharp. A world with only the visible sector and its exact mirror copy gives equality.

## How it follows from the hypothesis

1. Split the total sum over species into dark rows (species minus ordinary) and visible rows (ordinary). This uses `Finset.sum_sdiff` with `ordinary ⊆ species`.
2. In the visible rows, drop every force that is not ordinary. Squares are nonnegative, so the visible rows are at least the visible block `V`.
3. In the dark rows, keep only the twins. Each twin `σ p` is non-ordinary, so the image `σ(ordinary)` lies inside species minus ordinary. Every row sum is nonnegative. Because `σ` is injective on ordinary species, the sum over that image equals the sum over ordinary `p` of the row of `σ p`.
4. For each ordinary `p`, restrict the row of `σ p` to the mirror forces `τ(ordinaryForces)`. These lie in `forces` because each `τ f` is in `forces \ ordinaryForces`. `τ` is injective, so this becomes the sum over ordinary `f` of `charge(σ p, τ f)^2`. The charge-copy clause turns that into the sum of `charge(p, f)^2`.
5. Summing step 4 over `p` shows the dark rows are at least `V`. Adding steps 1, 2 and 5 gives total ≥ `V + V = 2V`.

The disjointness of the two copies is what makes this work. It holds because twins are non-ordinary species: the copy of `V` found in step 5 sits in different rows from the copy in step 2, so the two cannot be counted as one.

## Why the hypothesis is needed

Take a world with one visible species carrying unit charge under one visible force, plus one inert dark species and no other force. It meets every World axiom, including positive dark-matter density. Its visible content is 1 and its total content is also 1. Then 2 ≤ 1 is false, so Result fails. Without a mirror sector, nothing forces a second copy of the visible charges to exist.

```lean
/-- Squared gauge-charge content of the visible sector: ordinary species, ordinary forces. -/
def visibleChargeSq (w : World) : ℝ :=
  ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2

/-- Squared gauge-charge content of the whole world: all species, all forces. -/
def totalChargeSq (w : World) : ℝ :=
  ∑ q ∈ w.species, ∑ g ∈ w.forces, w.charge q g ^ 2

/-- The world's total squared gauge charge is at least twice the visible sector's. -/
def Result (w : World) : Prop := 2 * visibleChargeSq w ≤ totalChargeSq w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** The headline matches Result. Result says only that `2 * visibleChargeSq w ≤ totalChargeSq w`, an inequality between two sums of squares. The English then claims more than that:
- "Whatever charge the Standard-Model sector carries appears a second time, in full," and "the visible gauge structure cannot be the only charged structure." Result doesn't say this. A world with no copy at all can satisfy Result, for example one dark species charged under some other force with large enough charge. So Result does not imply a second copy.
- "The bound is sharp," with equality for an exact mirror world. That is a separate claim, and nothing in Result proves it.
- The reading about one-loop vacuum polarization and running couplings is decoration. Result sums squared charges over every pair of species and force, with no group theory, no restriction to abelian forces, and no multiplicities. Sums across different forces have no meaning for running, since each force runs separately.

**2. FROM_WILD: NO.** Result just restates part of the Hypothesis. The clause `charge(σp, τf) = charge(p, f)`, together with "σ is injective into non-ordinary species" and "τ is injective into forces", writes a disjoint copy of the visible charge block into the model by hand. Result then says a disjoint copy of a block of non-negative squares adds at least that block again. That is basic bookkeeping with finite sums. The physically wild parts of the hypothesis are never used: mirror matter as dark matter (the abundance clause), equal masses, and the absence of cross-couplings. Result follows from the encoded copy plus the fact that squares are non-negative. It says nothing about mirror stars or neutron oscillation into the mirror sector.

**3. NOVELTY: KNOWN.** The mirror model is defined as an exact copy of the Standard Model's gauge group and particle content, with the same couplings. So the doubled charged content, and identical beta functions in each sector, is built into the model and standard in the literature. I found no paper stating this exact inequality, but it is a trivial restatement of that defining property, not a new result. One search ("mirror matter twin sector gauge charges doubled … beta function") found these sources:
- [arXiv:1911.05085](https://arxiv.org/pdf/1911.05085): couplings run the same way in both sectors, with matching beta coefficients.
- [arXiv:2004.10761](https://arxiv.org/pdf/2004.10761): twin charges and twin-sector beta coefficients.
- [arXiv:1501.07890](https://arxiv.org/pdf/1501.07890)
- [hep-ph/0312335](https://arxiv.org/pdf/hep-ph/0312335): mirror-world review.

**Verdict: don't keep it.** The Hypothesis states that a copy exists, and Result just tallies that copy. The English also claims more than the Result proves.
