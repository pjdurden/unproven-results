# Fewer preons than fermions force an energetically allowed transmutation of quarks and leptons

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [069-fewer-preons-than-fermions-force-an-energetically-allowed-tr-try1.lean](069-fewer-preons-than-fermions-force-an-energetically-allowed-tr-try1.lean)

## Result

In the World there are two nonempty collections of quarks and leptons, A and B, such that:

- no fermion species occurs in both;
- A and B contain exactly the same basic constituents, species by species and with multiplicity;
- A and B have the same total electric charge;
- the total rest mass of B is at most that of A, so rest energy does not forbid A → B;
- every fermion taking part has nonzero size.

So there is a process A → B that only reshuffles constituents and replaces some quarks and leptons by entirely different ones. Every additive quantum number carried by the constituents is the same on both sides. The twelve separate fermion numbers therefore cannot all be protected by conservation of constituents.

The result concerns bookkeeping and rest energy. It gives no rate for the process, since the model contains no dynamics.

## How it follows from the hypothesis

1. Assign to each of the 12 fermions the integer vector counting how often each used basic species occurs in it. By the hypothesis, these 12 vectors live in a space of dimension less than 12. They are therefore linearly dependent over the integers (`exists_relation`).
2. This gives integers c(f), not all zero, with the sum of c(f) · content(f) equal to zero for every basic species. Species that are never used contribute zero trivially.
3. Let A contain c(f) copies of f where c(f) is positive, and let B contain −c(f) copies where c(f) is negative. No species is in both, and the relation says the constituent totals agree (`balance`).
4. Neither side is empty. If one were, the common constituent total would be zero. Every fermion is made of something, so the other side would be empty too, making every c(f) zero (`eq_zero_of_totalContent`).
5. Total charge is a function of total constituent content, so the charges of A and B agree (`totalCharge_eq`).
6. Real masses are totally ordered, so one of the two directions does not increase rest mass. Name the sides so that this direction is A → B.
7. Each fermion has at least two constituents, so it is not pointlike and its radius is positive.

## Why the hypothesis is needed

In the Standard-Model-like world each fermion is its own basic field. The constituent total of a collection then records exactly how many of each fermion it contains (`elem_count`). Equal totals force A = B, and since A and B share no species, both are empty. The transmutation itself is therefore impossible there, quite apart from the statement about sizes. This is the theorem `needs`.

```lean
/-- Total constituent content of a collection holding `a f` copies of each fermion `f`. -/
def totalContent (w : World) (a : Fermion → ℕ) : Multiset (Fin w.nBasic) :=
  ∑ f, a f • w.content f

/-- Total observed electric charge of a collection. -/
def totalCharge (a : Fermion → ℕ) : ℚ :=
  ∑ f, (a f : ℚ) * smCharge f.2

/-- Total rest mass of a collection. -/
def totalMass (w : World) (a : Fermion → ℕ) : ℝ :=
  ∑ f, (a f : ℝ) * w.mass f

/-- There are nonempty collections `a`, `b` of quarks and leptons with no species in common,
with identical constituents and equal charge, such that turning `a` into `b` costs no rest
energy, and every participant has nonzero size. -/
def Result (w : World) : Prop :=
  ∃ a b : Fermion → ℕ,
    a ≠ 0 ∧ b ≠ 0 ∧
    (∀ f, a f = 0 ∨ b f = 0) ∧
    totalContent w a = totalContent w b ∧
    totalCharge a = totalCharge b ∧
    totalMass w b ≤ totalMass w a ∧
    (∀ f, (a f ≠ 0 ∨ b f ≠ 0) → 0 < w.radius f)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**Verdict:** not worth keeping. It is integer linear dependence applied to a constituent table, and the physics conclusion is standard preon lore.

**MATCH**
- The five bullets are a faithful reading of `Result`. The title and the prose around them claim more.
- "Force an energetically allowed transmutation" and "So there is a process A → B" are not in `Result`. It asserts two multiplicity functions with equal content, equal charge and ordered rest mass. The model has no processes.
- The gap matters. `Result` allows A = {one c quark}, B = {one u quark} whenever generations share content, as in the rishon witness. If their masses differ, an isolated 1 → 1 transition is forbidden by energy-momentum conservation, although total mass B ≤ total mass A holds. So "energetically allowed process" does not follow.
- Spin, colour and the presence of other particles are not modelled. The disclaimer about rates does not cover this.
- "Costs no rest energy" adds little. Reals are totally ordered, so one direction always satisfies it, and the sides are named afterwards.

**FROM_WILD**
- The wild claim is that quarks and leptons have insides (at least 2 constituents). That clause is used only for `0 < radius`, which is the modelling assumption `pointlike_iff` read back. It is decorative.
- Everything else survives without compositeness. Take 4 pointlike basic fields (u, d, e, ν types), with each fermion being a single field shared by all three generations. Nothing is composite, yet every clause of `Result` except the radius one holds, e.g. A = {gen-1 u}, B = {gen-2 u} (or the reverse, depending on mass).
- Compositeness alone does not give the result. If each fermion is made of two private species (24 in total), all are composite and no such A, B exist.
- The working input is only "fewer than 12 species used". That clause is genuinely needed, but it enters as a dimension count: 12 integer vectors in fewer than 12 dimensions are dependent. Splitting the relation by sign gives A and B, nonemptiness comes from `content_ne`, and equal charge comes from `charge_add`.
- `needs` shows only that the hypothesis cannot be dropped entirely. It does not show that the compositeness half matters.
- In the showcase case, where generations are excitations with the same content, the result is immediate: two fermions with identical content are interchangeable.

**NOVELTY**
- The physical idea is known: shared constituents allow quarks and leptons to change species by rearrangement, so separate fermion numbers are not protected.
- Harari's rishon paper gives a u + u rearrangement into a positron plus a d-type (anti)quark, with B and L violated but B − L conserved: https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf
- The Rishon model page gives the rearrangement behind p → π0 + e+, and says B and L are not conserved but B − L is: https://en.wikipedia.org/wiki/Rishon_model
- Search results on Eichten–Lane–Peskin (1983) and follow-ups report 't Hooft's argument that constituent exchange generates new four-fermion interactions, with flavour-changing processes such as K → μe setting limits on Λ. A later paper says non-diagonal contact terms are expected when fermions share constituents. Related hits: https://www.slac.stanford.edu/pubs/slacpubs/3000/slac-pub-3128.pdf ; https://arxiv.org/pdf/hep-ph/9509390
- A related paper on proton decay from compositeness: https://arxiv.org/pdf/2211.02211
- I did not find the exact general statement (fewer than 12 species implies disjoint A and B with equal content). It is a routine corollary of rank-nullity, so I do not count it as new physics.
- Caveat: Harari's process uses antiparticles, while this model counts only the 12 fermions, so it is the same mechanism but not a literal instance of `Result`.

**Searches run**
- Preon/rishon rearrangement and B, L violation.
- Constituent interchange and flavour change (Eichten–Lane–Peskin).
- Preon-number linear dependence and fermion-number theorems.
- I fetched only the Rishon model page. The other sources were judged from search summaries, not read in full.
