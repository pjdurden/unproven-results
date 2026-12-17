# Mirror matter at least doubles the total squared gauge coupling

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [081-mirror-matter-at-least-doubles-the-total-squared-gauge-coupl-try3.lean](081-mirror-matter-at-least-doubles-the-total-squared-gauge-coupl-try3.lean)

## Result
Take the squared coupling `charge p f ^ 2` and add it up over every species and every force in the world. The total is at least twice the same sum taken over visible species and visible forces only. Put another way, the hidden part of the charge table has at least as much squared coupling as the whole visible sector. This holds no matter how the visible charges are arranged. The bound uses all of the visible charge structure, not just one charged particle.

## How it follows from the hypothesis
1. Take the twin map σ and the mirror-force map τ from the hypothesis. Define the pair map g(p, f) = (σ p, τ f) on the visible block A = ordinary × ordinaryForces.
2. g is injective on A, because σ is injective on visible species and τ is injective on visible forces.
3. A and its image g(A) do not overlap. Every twin σ p is non-ordinary, so no pair in g(A) has a visible first entry.
4. A and g(A) both lie inside the full table species × forces. Twins are species, and mirror forces are forces.
5. Because g is injective, the sum over g(A) of `charge²` equals the sum over A of `charge(σ p, τ f)²`. The mirrored-charge clause says `charge(σ p, τ f) = charge(p, f)`. So the sum over g(A) equals the visible sum over A.
6. Squares are nonnegative, so the full sum is at least the sum over the disjoint union A ∪ g(A). That is twice the visible sum.

## Why the hypothesis is needed
Take a world with species {0, 1}, visible species {0}, and a single force {0}, which is visible. Species 0 has coupling 1 and species 1 has coupling 0. The visible sum is 1, so twice it is 2, but the total over all species and forces is only 1. Result fails. No mirror force exists there, so the hypothesis fails too.

```lean
/-- The squared couplings summed over all species and all forces are at least twice the
squared couplings summed over visible species and visible forces. -/
def Result (w : World) : Prop :=
  2 * (∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2)
    ≤ ∑ p ∈ w.species, ∑ f ∈ w.forces, w.charge p f ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the full sum of squared couplings is at least twice the visible-block sum, which is what `Result` states. Saying "the hidden part of the charge table has at least as much as the visible sector" means the same thing: the total minus the visible block is at least the visible block. "Holds no matter how the visible charges are arranged" is true under the hypothesis. The title "Mirror matter at least doubles…" slightly oversells it. The bound comes only from the twin and mirror-force structure, not from mirror matter being the dark matter. That does not change the math.
- **From wild: no.** This is a restatement plus counting. The Lean `Hypothesis` explicitly sets up a pair map σ×τ that is injective on the visible block, sends it to a block disjoint from it, and has `charge(σp, τf) = charge(p,f)`. The Result just adds the copied block to the original block, using injectivity, disjointness and squares being non-negative. Those are known finite-sum facts. Only one clause is really used: the charge-copy clause together with injectivity and non-ordinarity. The physically wild parts play no role: mirror matter being the dark matter (`abundance` sum = `dmDensity`), equal masses, and the twins being blind to ordinary forces (`charge(σp,f)=0`, `charge(p,τf)=0`). So the dark-matter claim is decorative. In plain terms, the content is "if you put a second copy of the charge table into the full table, the sum of squares at least doubles." That is the definition of a mirror sector, not a consequence of it. The counterexample world only shows that the copy clause is needed. It does not show that anything wild is needed. The result has no observable meaning either. A sum of squared charges over a labelled species-by-force table is not a measurable physical quantity, and it does not depend on any parameter that the PSI n–n′ constraints touch.
- **Novelty: known.** Mirror models are built as G×G′ with an exact copy of the Standard Model and identical gauge couplings, enforced by mirror parity. That makes every gauge-coupling invariant of the hidden sector equal to the visible one, so "at least double" is immediate (it holds with equality when there are no cross couplings). One standard search confirmed this is the textbook setup (Berezhiani; Foot reviews). Nobody would publish this inequality as a result because it is the premise of the model.
- **Verdict: discard.** This is a tautology about a duplicated table, with no link to dark matter or to experiment.

Sources:
- [Berezhiani, hep-ph/0312335](https://arxiv.org/pdf/hep-ph/0312335)
- [Berezhiani, hep-ph/0409185](https://arxiv.org/pdf/hep-ph/0409185)
- [Foot, Mirror dark matter review, 1401.3965](https://arxiv.org/pdf/1401.3965)
- [Modified BBN with non-standard neutron sources, 1405.1718](https://arxiv.org/pdf/1405.1718)
- [Experimental implications of mirror matter-type dark matter, astro-ph/0309330](https://arxiv.org/pdf/astro-ph/0309330)
- [Mirror star MACHOs, astro-ph/0507153](https://arxiv.org/pdf/astro-ph/0507153)
- [hep-ph/0508233](https://arxiv.org/pdf/hep-ph/0508233)
- [DAMA and asymmetric mirror matter, 1507.04317](https://arxiv.org/pdf/1507.04317)
- [Millicharged particles review, 0809.4854](https://arxiv.org/pdf/0809.4854)
