# Preon-built quarks and leptons always admit a constituent-conserving, charge-conserving, energetically downhill conversion of one collection into a completely different one

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [069-preon-built-quarks-and-leptons-always-admit-a-constituent-co-try3.lean](069-preon-built-quarks-and-leptons-always-admit-a-constituent-co-try3.lean)

## Result

Suppose the twelve quarks and leptons are bound states of fewer basic species. Then there are two nonempty finite collections A and B of quarks and leptons (repeats allowed) with these properties:

1. No particle species occurs in both A and B.
2. A and B contain exactly the same basic constituents, species by species, with the same multiplicities.
3. A and B have the same total electric charge.
4. The total rest mass of B is at most that of A, so A → B needs no energy input.
5. Every particle taking part has nonzero size.

So A can be turned into B purely by regrouping constituents. Nothing carried additively by the constituents, electric charge included, can forbid this. Every fermion species present in A disappears entirely. The twelve separate fermion-species numbers therefore cannot all be consequences of constituent conservation. If one of them is respected in every process, something beyond the constituent count must protect it.

The theorem concerns bookkeeping and rest energy. It does not compute a rate, and it does not address spin or the binding dynamics.

## How it follows from the hypothesis

1. Write each fermion as an integer vector listing how many times each used basic species occurs in it (`cnt`).
2. The hypothesis says fewer than 12 species are used. Twelve integer vectors with fewer than 12 coordinates are linearly dependent over the integers. This gives integers g(f), not all zero, with Σ g(f) · (number of p in f) = 0 for every basic species p (`exists_relation`).
3. Put g(f) copies of f into A when g(f) is positive, and −g(f) copies of f into B when g(f) is negative. The collections share no species (`pile`, `mem_pile`).
4. Separating the positive and negative parts of the relation shows that A and B have identical constituents (`balance`, `count_insides_pile`).
5. One of A and B is nonempty because g is not zero. Every fermion is made of something, so the other collection must also be nonempty (`insides_ne`, `exists_reshuffle`).
6. Charge is additive over constituents, so identical constituents give identical total charge (`charge_insides`).
7. The relation can be read in either direction. Choose the direction in which total mass does not increase.
8. The hypothesis says each fermion has at least two constituents. By the size rule none is pointlike, so every participant has positive radius.

## Why the hypothesis is needed

In the Standard-Model-like world every fermion is its own basic field. Equal constituents then force equal collections, so A and B cannot be disjoint and nonempty. This is the Lean theorem `needs`.

Each half of the hypothesis matters. These two examples are explanatory and are not in the Lean file:

- **Dropping "fewer species".** Let every fermion consist of its own private field plus one common neutral field. All fermions are composite, but there are 13 species and the private fields rule out any conversion.
- **Dropping "at least two constituents".** Let two neutrinos be the same single pointlike field and let the other ten fermions be ten further single fields. Only 11 species are used, but the only conversions exchange the two pointlike neutrinos, so the size property fails.

```lean
/-- All basic constituents contained in a collection of quarks and leptons,
counted with multiplicity. -/
def insides (w : World) (A : Multiset Fermion) : Multiset (Fin w.nBasic) :=
  (A.map w.content).sum

/-- Total observed electric charge of a collection of quarks and leptons. -/
def totalCharge (A : Multiset Fermion) : ℚ :=
  (A.map (fun f => smCharge f.2)).sum

/-- Total rest mass of a collection of quarks and leptons. -/
def totalMass (w : World) (A : Multiset Fermion) : ℝ :=
  (A.map w.mass).sum

/-- There are two nonempty collections `A`, `B` of quarks and leptons with no species in
common, having exactly the same basic constituents and the same electric charge, such that
`A → B` does not increase the total rest mass, and every participant has nonzero size. -/
def Result (w : World) : Prop :=
  ∃ A B : Multiset Fermion,
    A ≠ 0 ∧ B ≠ 0 ∧
    (∀ f ∈ A, f ∉ B) ∧
    insides w A = insides w B ∧
    totalCharge A = totalCharge B ∧
    totalMass w B ≤ totalMass w A ∧
    (∀ f, f ∈ A ∨ f ∈ B → 0 < w.radius f)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH**
- The numbered body (items 1–5) follows `Result` closely, but the headline claims more. It says the conversion is "always … energetically downhill", while `Result` only gives `totalMass w B ≤ totalMass w A`.
- The file's own `rishonWorld` refutes the strict reading. Every mass there is 0, so the hypothesis holds and no conversion goes downhill.
- "Conversion" is also generous. `Result` asserts that two multisets with equal totals exist. It contains no process, spin, colour or dynamics. The text admits most of this, but the headline does not.
- Rewording to "not energetically uphill" and "constituent-balanced pair of collections" would fix the match.

**FROM_WILD** (the closer call)
- *In its favour:* the hypothesis is not idle. `Result` fails in `elementaryWorld`, and "fewer than 12 species" is needed for the linear-dependence step.
- *Compositeness is decorative.* The wild claim is that quarks and leptons have insides. The clause "at least 2 constituents" is used only for item 5, nonzero radius. That is the modelling axiom `pointlike_iff` read backwards, so it restates the hypothesis.
- *Items 1–4 do not need compositeness.* They follow from the species count alone, even if some or all fermions are single basic fields.
- *The rest is bookkeeping.* Twelve integer vectors in fewer than 12 dimensions are dependent, and the relation is split by sign. Charge balance is the axiom `charge_add` summed. The mass condition comes from naming the lighter side B, so it carries no physical information.
- *The motivating case is trivial.* If generations are excitations with the same content, A = {μ}, B = {e} works at once when m_e ≤ m_μ.

**NOVELTY**
- I did not find this exact 12-fermion theorem stated in the preon literature. I mark it KNOWN because both the physics and the mathematics are standard, and combining them is immediate.
- *Physics:* Harari's 1979 rishon paper gives the rearrangement (TTV)+(TTV) → (TVV)+(TTT) and identifies it with the proton-decay process of grand unification. I saw this only in a search extract, because my direct fetch of the PDF failed. https://www.weizmann.ac.il/particle/harari/sites/particle.harari/files/uploads/schematic_model_of_quarks_and_leptons.pdf
- *Physics:* Wikipedia's rishon page gives d+u+u → d+d+e⁺ and says B and L are not conserved while B−L is. https://en.wikipedia.org/wiki/Rishon_model
- *Physics:* Dugne, Fredriksson and Hansson discuss transitions between quarks with the same net preon flavour, lepton-number violation and possible proton decay (search extract). https://arxiv.org/pdf/hep-ph/0208135
- *Physics:* a SLAC paper covers flavour-changing processes such as K→μe in composite models (search extract). https://www.slac.stanford.edu/pubs/slacpubs/3000/slac-pub-3128.pdf
- *Mathematics:* this is the standard counting rule of chemical stoichiometry. With more species than elements, a balanced reaction must exist, and the number of independent reactions is species minus the rank of the formula matrix. The searches returned the Smith–Missen framework but not that formula verbatim; it follows from rank–nullity. https://peer.asee.org/7229.pdf ; https://sites.chemengr.ucsb.edu/~ceweb/faculty/doherty/pdfs/molebal.pdf

**Searches run:** preon rearrangement with B/L violation; rishon u+u → d̄+e⁺; preon number with linear dependence or null space; stoichiometry formula-matrix rank (two searches); same-preon-content generations with μ→e and K→μe.

**Verdict:** not worth keeping. It is the stoichiometry counting rule applied to preons, and its best-known physical consequence has been in the literature since 1979.
