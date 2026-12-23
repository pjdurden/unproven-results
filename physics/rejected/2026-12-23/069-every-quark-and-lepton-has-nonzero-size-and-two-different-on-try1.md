# Every quark and lepton has nonzero size, and two different ones share a basic constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [069-every-quark-and-lepton-has-nonzero-size-and-two-different-on-try1.lean](069-every-quark-and-lepton-has-nonzero-size-and-two-different-on-try1.lean)

## Result
In any world that satisfies the preon hypothesis, two things hold:
1. Every quark and lepton has strictly positive spatial size. None of them is pointlike.
2. There are two *different* observed fermions that contain the same basic species.

Point 2 has a physical reading. Two distinct quarks or leptons share a preon. That opens a channel for a contact interaction between different observed species, through exchange or rearrangement of the shared constituent. No such channel exists when every fermion is its own elementary field.

## How it follows from the hypothesis
1. **Positive size.** Fix a fermion f. By the hypothesis, f has at least 2 constituents, so it does not have exactly 1. The `pointlike_iff` axiom says radius f = 0 exactly when f has 1 constituent. So radius f ≠ 0. Since radius f ≥ 0, we get radius f > 0.
2. **Shared constituent, by contradiction.** Suppose no two distinct fermions have a constituent species in common.
3. Every content multiset is nonempty, so for each fermion we can choose one basic species that occurs in it. Call this choice `pick`.
4. Each `pick f` lies in the set of constituents actually used.
5. `pick` is injective. If `pick a = pick b` with a ≠ b, then that species occurs in both a and b, which contradicts step 2.
6. An injective map from the 12 fermions into the used constituents gives 12 ≤ (number of used constituents). The second clause of the hypothesis says that number is less than 12. This is a contradiction.

## Why the hypothesis is needed
Take the Standard-Model-like `elementaryWorld`. There, every quark and lepton is its own pointlike basic field, with radius 0. So part 1 of the Result already fails. Part 2 fails too, because the 12 fermions use 12 separate species and no two of them overlap.

The pigeonhole step uses the "fewer basic species" clause. The positive-size step uses the "at least two constituents" clause. The basic modelling axioms alone imply neither.

```lean
/-- Compositeness signatures: every quark/lepton has finite (nonzero) size, and two
distinct observed fermions contain a common basic constituent. -/
def Result (w : World) : Prop :=
  (∀ f : Fermion, 0 < w.radius f) ∧
  ∃ f g : Fermion, f ≠ g ∧ ∃ b : Fin w.nBasic, b ∈ w.content f ∧ b ∈ w.content g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Not worth keeping.** Both parts of the Result are true by construction. Neither depends on any physics of compositeness.

- **MATCH:** The headline English claim ("every quark/lepton has nonzero size, and two different ones share a basic constituent") matches `Result` exactly. Two caveats:
  - The "physical reading" goes beyond what is proved. It says a shared preon "opens a channel for a contact interaction between different observed species". `Result` has no dynamics, no interactions and no scale, so nothing like that is shown.
  - `f ≠ g` is satisfied by the same type in two different generations, e.g. u in generation 1 and u in generation 2. So the witness for "different species" can be trivial. In the rishon world every generation has identical content.
- **FROM_WILD = NO:**
  - **Part 1 (positive size)** comes straight from the modelling axiom `pointlike_iff` (radius = 0 ⇔ exactly one constituent) combined with "≥2 constituents". The axiom builds in "composite ⇔ extended" by definition, so this part just restates the hypothesis through an assumption.
  - **Part 2 (shared constituent)** is the pigeonhole principle applied to the "fewer basic species than 12" clause. That clause is a counting condition, and any injective assignment would fail it trivially. The physics (preons, binding, the generations as excitations) plays no role.
  - So the Result follows from known mathematics plus a definitional axiom. The hypothesis is only used as an unpacked definition.
- **NOVELTY = KNOWN:** Both signatures are textbook compositeness phenomenology:
  - finite size / form factors, with scale Λ;
  - non-diagonal contact interactions, which are "expected if different fermions share common constituents".
  
  Both go back to Eichten–Lane–Peskin (1983) and appear in the PDG compositeness review.
- **Searches:** one query, "quark lepton compositeness contact interactions shared constituents finite size Eichten Lane Peskin".
- **Sources:**
  - [SLAC-PUB-3128 (Eichten–Lane–Peskin era)](https://www.slac.stanford.edu/pubs/slacpubs/3000/slac-pub-3128.pdf)
  - [PDG 1999 quark/lepton compositeness review](https://ccwww.kek.jp/pdg/1999/quarklep_s054.pdf)
  - [PDG 2001 compositeness review](https://ccwww.kek.jp/pdg/2001/quarklep_s054.pdf)
  - [hep-ph/9801258 (Eichten–Keller)](https://arxiv.org/pdf/hep-ph/9801258)
  - [Testing the compositeness of quarks and leptons](https://typeset.io/pdf/testing-the-compositeness-of-quarks-and-leptons-2ssg49ezau.pdf)
  - [HERA eq contact interactions, hep-ex/0305015](https://arxiv.org/pdf/hep-ex/0305015)
