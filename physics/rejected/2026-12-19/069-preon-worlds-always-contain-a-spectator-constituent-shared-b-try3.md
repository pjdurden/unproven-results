# Preon worlds always contain a spectator constituent shared by two different quarks or leptons

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [069-preon-worlds-always-contain-a-spectator-constituent-shared-b-try3.lean](069-preon-worlds-always-contain-a-spectator-constituent-shared-b-try3.lean)

## Result
In any world where quarks and leptons are preon bound states, there are two different observed fermions f ≠ f′ and one basic constituent b that both of them contain. The constituent b is never the whole particle. Once b is removed, each fermion still has a nonempty remainder cluster. The charge difference between the two remainder clusters equals the observed charge difference Q_f − Q_f′.

In physical terms, f can turn into f′ by swapping one proper sub-cluster for another while b stays put as a spectator. This is like the spectator quark in a hadron decay. The swapped cluster carries exactly the observed charge difference. In the Standard Model picture this fails, because no two quarks or leptons share anything.

## How it follows from the hypothesis
1. Every fermion's content is nonempty (`content_ne`). So for each fermion f we can choose a constituent g(f) ∈ content f.
2. Each g(f) is one of the species actually used. So g maps the 12 fermions into `constituentsUsed w`.
3. The hypothesis says fewer than 12 species are used. By pigeonhole, g is not injective: there are f ≠ f′ with g(f) = g(f′) =: b. So b lies in both contents.
4. The hypothesis also says every fermion has at least 2 constituents. Since content f = b :: (content f).erase b, the remainder has card ≥ 1, so it is nonempty. The same holds for f′.
5. From content = b :: remainder, charge additivity gives Q_f = q_b + Q(remainder_f) and Q_f′ = q_b + Q(remainder_f′). Subtracting cancels the spectator's charge, which gives the charge relation.

## Why the hypothesis is needed
Both parts of the hypothesis are used:
- "Fewer species" drives the pigeonhole in step 3.
- "At least two constituents" makes the remainders nonempty in step 4. That is why b is a spectator and not the whole particle.

In `elementaryWorld` each fermion is its own single basic field, and the map f ↦ field is injective. So no two distinct fermions share a constituent, and Result fails.

```lean
/-- What is left of fermion `f` after removing one copy of constituent `b`. -/
def remainder (w : World) (f : Fermion) (b : Fin w.nBasic) : Multiset (Fin w.nBasic) :=
  (w.content f).erase b

/-- Total electric charge of a cluster of basic fields. -/
def clusterCharge (w : World) (m : Multiset (Fin w.nBasic)) : ℚ :=
  (m.map w.basicCharge).sum

/-- Two distinct quarks/leptons share a spectator constituent `b`; each keeps a nonempty
remainder, and the remainders' charge difference equals the observed charge difference. -/
def Result (w : World) : Prop :=
  ∃ f f' : Fermion, f ≠ f' ∧ ∃ b : Fin w.nBasic,
    b ∈ w.content f ∧ b ∈ w.content f' ∧
    remainder w f b ≠ 0 ∧ remainder w f' b ≠ 0 ∧
    clusterCharge w (remainder w f b) - clusterCharge w (remainder w f' b)
      = smCharge f.2 - smCharge f'.2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English (f ≠ f′, a shared b, both remainders nonempty, the charge-difference equation) matches `Result`. But the English also says more than `Result` does. "f can turn into f′ by swapping one proper sub-cluster for another while b stays put as a spectator, like the spectator quark in a hadron decay" claims something about transitions and dynamics, and `Result` has no transitions, interactions, conservation laws or decay amplitudes. The phrase "the swapped cluster carries exactly the observed charge difference" makes it sound like a prediction, but it is just bookkeeping. The claim that `Result` fails in the Standard Model world is not proved either: only `notAlways` for `Hypothesis` is proved. Because of these additions the answer is NO.
- **FROM_WILD.** The proof is a pigeonhole step (12 fermions mapped into fewer than 12 used species, so two fermions share a constituent), then "card ≥ 2 so the remainder after erasing one element is nonempty", then a charge identity. That identity is just `charge_add` with the shared q_b cancelled, so it is a modelling assumption, not physics. The hypothesis is used only through its two counting clauses, and in the most direct way possible: `Result` restates them as "fewer species than particles, and each particle has more than one part". No dynamics, binding, generations, compositeness scale or mass relation is involved. The `mass` and `radius` fields are never used. The "fewer species" clause is basically the definition of preon economy, and constituents being shared is exactly what that definition means. That is a trivial or definitional use, so the answer is NO.
- **NOVELTY.** Common constituents and charge differences coming from regrouped sub-constituents are the reason preon models exist. Wikipedia says preons are meant to explain quarks "as composed of similar preons, with incremental differences accounting for charge". Heuson argues the quark–lepton charge connection comes from common constituents, and that changes of identity are regroupings of constituents, like chemical reactions. Explicit models such as rishons (Harari, Shupe) and the Preon Trinity have fermions sharing T/V or dipreon constituents. My search found no source using the exact phrase "spectator preon", but the content is textbook-level and implicit in every economical preon model. I'm calling it KNOWN.
- **Verdict:** not worth keeping. It is a pigeonhole restatement of the hypothesis's counting clauses plus additive-charge bookkeeping, and the English overstates it with dynamical language.
- **Search:** "preon models quarks leptons share common constituents spectator preon transitions charge"
- **Sources:**
  - [Wikipedia: Preon](https://EN.wikipedia.com/wiki/Preon)
  - [Heuson, hep-ph/9904493](https://arxiv.org/pdf/hep-ph/9904493)
  - [Heuson, hep-ph/9909569](https://arxiv.org/pdf/hep-ph/9909569)
  - [Dugne–Fredriksson–Hansson, Preon Trinity, hep-ph/0208135](https://arxiv.org/pdf/hep-ph/0208135)
  - [hep-ph/9709227](https://arxiv.org/pdf/hep-ph/9709227v2)
  - [hep-ph/9802339](https://ar5iv.labs.arxiv.org/html/hep-ph/9802339)
