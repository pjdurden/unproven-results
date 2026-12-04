# Preon numbers cannot keep all twelve quark and lepton flavours separately conserved

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [069-preon-numbers-cannot-keep-all-twelve-quark-and-lepton-flavou-try2.lean](069-preon-numbers-cannot-keep-all-twelve-quark-and-lepton-flavou-try2.lean)

## Result

Assume the preon hypothesis holds. Then there are two disjoint, non-empty collections of observed quarks and leptons that are made of exactly the same constituents. Call them A, with `a f` copies of fermion f, and B, with `b f` copies. Their multisets of basic fields are equal, so every preon species number has the same value in A and in B. The two collections also have the same total electric charge.

So there is a process A → B between different sets of flavours that conserves every preon number at once. Preon-number conservation cannot forbid it. Only the binding dynamics or an extra symmetry can. This never happens in the Standard Model picture, where each fermion is its own basic field with its own conserved number.

## How it follows from the hypothesis

1. Keep only the set U of basic species that are actually used. Write each fermion f as an integer vector `v f : U → ℤ` that counts how many of each species f contains.
2. The hypothesis says |U| < 12. The free ℤ-module `U → ℤ` has rank |U| and holds 12 such vectors, so they are linearly dependent (`LinearIndependent.fintype_card_le_finrank`). This gives integers g, not all zero, with Σ g f · count_s(f) = 0 for every species s in U.
3. A species outside U is in no fermion, so the same identity holds for every basic species. If needed, replace g by −g so that some g f₀ > 0.
4. Split g into a positive part a f = max(g f, 0) and a negative part b f = max(−g f, 0). For each f, a f or b f is zero, so the collections are disjoint. Also a f₀ ≠ 0.
5. Count each species on both sides. By step 3 the counts agree, so the constituent multisets Σ a f • content f and Σ b f • content f are equal.
6. B is non-empty. If it were empty, the right side would be zero. But f₀ appears in A with positive multiplicity and has non-empty content, so some species has a positive count on the left.
7. Charge adds up over constituents, so total charge is an additive function of the constituent multiset. Equal multisets therefore have equal total charge.

## Why the hypothesis is needed

In `elementaryWorld`, each fermion is a single basic field of its own, and different fermions use different fields. Counting the field of f₀ in both collections gives a f₀ = b f₀. Disjointness then forces a f₀ = 0, which contradicts a f₀ ≠ 0. So `Result` fails in that world. The whole argument depends on there being fewer basic species than observed fermions.

```lean
/-- Constituent content of a collection containing `n f` copies of each observed fermion `f`. -/
def preonContent (w : World) (n : Fermion → ℕ) : Multiset (Fin w.nBasic) :=
  ∑ f, n f • w.content f

/-- Total electric charge of a collection containing `n f` copies of each fermion `f`. -/
def totalCharge (n : Fermion → ℕ) : ℚ := ∑ f, (n f : ℚ) * smCharge f.2

/-- There is a rearrangement A → B between two disjoint, non-empty collections of observed
quarks and leptons that have identical constituent content (every preon number conserved)
and equal electric charge. -/
def Result (w : World) : Prop :=
  ∃ a b : Fermion → ℕ,
    (∃ f, a f ≠ 0) ∧ (∃ f, b f ≠ 0) ∧ (∀ f, a f = 0 ∨ b f = 0) ∧
    preonContent w a = preonContent w b ∧ totalCharge a = totalCharge b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text states Result accurately: two disjoint, non-empty collections with equal multisets of constituents and equal charge. Two lines go beyond the theorem, but they are commentary, not new claims. "Only binding dynamics or an extra symmetry can forbid it" is interpretation. "Never happens in the SM picture" is the separate `elementaryWorld` remark. The title, "cannot keep all twelve flavours separately conserved", is a fair reading. The equal-charge clause adds nothing: it follows from equal content plus `charge_add`, which is a modelling assumption.
- **FROM_WILD: NO.** The proof never uses the wild part of the hypothesis, which is compositeness (each fermion having at least 2 constituents). The only input is the second conjunct, "|constituents used| < 12". From there it is rank and nullity: 12 integer vectors in a free module of rank below 12 must be linearly dependent, and splitting the dependency into positive and negative parts gives the two collections. Drop compositeness entirely and the result still holds. If two elementary fermions shared one basic field (card = 1, fewer than 12 species), pigeonhole alone gives A = {f}, B = {f'}.
  - The witness case is even more trivial. In `rishonWorld` every generation has the same content, so A = {e}, B = {μ} works at once.
  - So the result is a restatement of "fewer conserved labels than flavours" plus standard linear algebra. The hypothesis is used in a decorative, counting-only way, not physically.
- **NOVELTY.** This is textbook preon physics. Preon-number conservation fixes far fewer charges than there are flavours, so flavour-changing and B/L-violating rearrangements are allowed unless the dynamics or extra symmetries forbid them. The rishon model is the standard example. Harari (1979) noted that only B−L survives as long as the net rishon number is conserved, and the model allows proton-decay rearrangements such as VVT+TVT+VTT → VVT+VVT+TTT. Harari–Seiberg (1981) identified one rishon U(1) as B−L. In the literature, compositeness-scale bounds from flavour-changing processes rest on exactly this point.
- **Verdict:** discard. The formal result is a counting tautology that is independent of compositeness, and it is physically well known.
- Search: "rishon model rishon number conservation baryon lepton number violation B-L Harari Seiberg".

Sources:
- [Rishon model (Wikipedia)](https://en.wikipedia.org/wiki/Rishon_model)
- [Harari, schematic model of quarks and leptons](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf)
- [Harari–Seiberg, Phys. Lett. B 98](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/physics_letters_b_vol98.pdf)
- [Harari–Seiberg, Nucl. Phys. B 204](https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/nuclear_physicsb_vol204.pdf)
- [The Harari-Shupe Observation without Preons (arXiv:1503.07773)](https://arxiv.org/pdf/1503.07773)
