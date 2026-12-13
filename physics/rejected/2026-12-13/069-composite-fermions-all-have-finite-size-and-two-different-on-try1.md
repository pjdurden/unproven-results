# Composite fermions all have finite size, and two different ones must share a constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [069-composite-fermions-all-have-finite-size-and-two-different-on-try1.lean](069-composite-fermions-all-have-finite-size-and-two-different-on-try1.lean)

## Result
Take any world where the preon hypothesis holds. Two things follow:
1. Every quark and lepton, in all three generations, has a strictly positive radius. None of them is pointlike.
2. There are two different quarks or leptons that contain a common basic constituent.

The first claim gives a lower bound on the size of every observed fermion. This is the kind of quantity that contact-interaction searches at colliders bound from above. The second claim says the observed fermions cannot each have their own private building blocks. The preon theory has to reuse the same constituent in at least two different particles.

## How it follows from the hypothesis
1. Fix a fermion f. Its radius is nonnegative. Suppose the radius were zero. The `pointlike_iff` axiom would then make f a single basic field, with exactly one constituent. But the hypothesis says f has at least two constituents. So the radius is not zero, which means it is strictly positive.
2. For the sharing claim, argue by contradiction. Suppose no basic species appears in two different fermions.
3. Every fermion has nonempty content (`content_ne`). So we can pick one constituent φ(f) for each of the 12 fermions.
4. The choice φ is injective. If φ(f) = φ(g) with f ≠ g, then that species would sit in both f and g, which step 2 rules out.
5. Every φ(f) belongs to the set of constituents actually used. So the image of φ, which has 12 elements, is a subset of that set.
6. So at least 12 basic species are used. The hypothesis says fewer than 12 = |Fin 3 × Fin 4| are used. This is a contradiction.

## Why the hypothesis is needed
The Standard-Model-like `elementaryWorld` meets every modelling assumption, but each fermion there has radius 0, so the Result fails. Both parts of the hypothesis are used:
- The bound "at least two constituents" is what forces a positive radius.
- The count "fewer species than fermions" is what drives the pigeonhole argument that forces a shared constituent.

```lean
/-- Every quark and lepton has nonzero spatial size, and some two distinct
quarks/leptons contain a common basic constituent. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧
  ∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two items in the English claim do match `Result`: every fermion has a strictly positive radius, and two distinct fermions share a constituent. The commentary overclaims, though. It says part 1 "gives a lower bound on the size of every observed fermion" of the kind collider searches constrain. `Result` gives only `0 < radius`. There is no number, no scale and no link to Λ, so it is not a bound anyone could test. The commentary also says collider searches bound this quantity "from above", which turns the comparison into a contrast the theorem can't take part in. Read strictly, the English promises a physically meaningful bound and `Result` delivers only "not zero". Since I'm unsure, I answer NO.
- **FROM_WILD.** Neither part rests on the physics of the preon idea.
  - Part 1 comes from the modelling axiom `pointlike_iff` (radius = 0 ⟺ exactly one constituent) plus the "≥2 constituents" clause. That axiom defines "has size" as "is composite", so "composite ⇒ has size" is just the definition read back. It is circular.
  - Part 2 is the pigeonhole principle: 12 fermions with nonempty content, drawn from fewer than 12 used species. It is pure combinatorics about how "fewer, more basic" was encoded. No dynamics, charges or masses enter. `charge_add` and `mass` are never used.
  - The "why the hypothesis is needed" section only shows that the hypothesis isn't vacuous. It doesn't make the conclusion depend on anything wild.
- **NOVELTY.** Both statements are standard and true by definition in the literature. Composite fermions have a finite radius of about 1/Λ, and preon models such as rishon/Harari–Shupe and SUSY preon models build different quarks and leptons from the same preons. That shared construction is the whole point of "fewer, more basic particles". The search found this framing explicitly: the small fermion radius is tied to the compositeness scale, and quarks and leptons are built as composites of the same preons.
- **Verdict.** Discard. It is a definitional unfolding plus a pigeonhole argument, with physics language attached.

Sources:
- [Composite or Pre-Quark Models (Ole Miss)](https://www.phy.olemiss.edu/~luca/Topics/part/composite.html)
- [arXiv hep-ph/9212275](https://arxiv.org/pdf/hep-ph/9212275)
- [ar5iv hep-ph/9611343](https://ar5iv.arxiv.org/html/hep-ph/9611343)
- [Composite Leptons and Quarks from Hexad Preons (arXiv:1112.0181)](https://arxiv.org/pdf/1112.0181)
- [Composite model of quark-leptons and duality (hep-ph/0606042)](https://arxiv.org/pdf/hep-ph/0606042)
- [Composite quarks and leptons with embedded QCD (arXiv:2501.11607)](https://arxiv.org/pdf/2501.11607)
- [Preon (Wikipedia)](https://en.wikipedia.org/wiki/Preon)
