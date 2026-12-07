# Mirror matter at least doubles every visible mass level and the number of gauge forces

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [081-mirror-matter-at-least-doubles-every-visible-mass-level-and-try3.lean](081-mirror-matter-at-least-doubles-every-visible-mass-level-and-try3.lean)

## Result
Take any mass value m. Count the species in the whole world that have mass m. That count is at least twice the number of visible species with mass m. So every mass in the visible spectrum shows up at least twice as often once the dark sector is included: for each visible particle, a dark species of exactly the same mass must exist.

The same holds for forces. The total number of gauge interactions is at least twice the number of visible ones, so at least half of all forces act only in the hidden sector.

## How it follows from the hypothesis
1. General counting lemma (`two_mul_card_le`). Let A be a subset of a finite set B, and let σ be injective on A with σ(A) inside B \ A. Then 2|A| ≤ |B|. The proof:
   - The image σ(A) has |A| elements because σ is injective.
   - σ(A) sits inside B \ A, and |B \ A| + |A| = |B|.
2. Mass levels. Fix m. Let A be the visible species of mass m and B all species of mass m.
   - A is a subset of B because visible species are species.
   - The twin map σ is injective on A, since A lies inside the visible species.
   - For p in A, the twin σ p is a species that is not visible, and it has mass m because the hypothesis gives mass(σ p) = mass(p). So σ p is in B \ A.
   - Step 1 then gives 2|A| ≤ |B|.
3. Forces. Apply step 1 to the mirror-force map τ. It is injective on the visible forces and sends each one to a force that is not visible. This gives 2|visible forces| ≤ |forces|.

## Why the hypothesis is needed
Consider a world with species {0, 1}, visible species {0}, and a single force 0 that is visible. Dark matter is carried by species 1. Every World axiom holds, including positive dark matter density. But there is one force and one visible force, so 2·1 ≤ 1 fails. The force-doubling statement is false here, so Result is false. Without a mirror sector, nothing makes the hidden sector copy the visible spectrum or the visible gauge structure.

```lean
/-- Mirror doubling: every visible mass level is at least doubly populated in the full
spectrum, and at least half of all gauge forces are hidden. -/
def Result (w : World) : Prop :=
  (∀ m : ℝ, 2 * (w.ordinary.filter (fun p => w.mass p = m)).card ≤
      (w.species.filter (fun p => w.mass p = m)).card) ∧
  2 * w.ordinaryForces.card ≤ w.forces.card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Most of the English matches Result. The mass-level part is right: 2·|visible species of mass m| ≤ |all species of mass m|. One clause goes further than Result. The English says "at least half of all forces act only in the hidden sector." Result only says 2·|ordinaryForces| ≤ |forces|, i.e. at least half of the forces are not ordinary forces. The model never says a non-ordinary force can't couple to ordinary particles. The Hypothesis rules that out only for the mirror images τ(f), and Result doesn't mention couplings at all. So "act only in the hidden sector" is extra. Since I'm unsure about this point, the answer is NO.
- **FROM_WILD.** The proof is a counting fact: if a map is injective on A and sends A into B \ A, then 2|A| ≤ |B|. The parts of the Hypothesis it uses are (a) an injective map σ into the non-ordinary species, (b) a mass-preserving twin and (c) an injective map τ into the non-ordinary forces. Those parts just say "every visible particle and force has a distinct hidden twin," which is what "doubling" means. Result restates them as a cardinality bound. The bold physical claims play no part:
  - mirror matter is the dark matter (the abundance clause is unused);
  - the mirror forces copy the ordinary charges (unused);
  - the twins are blind to each other's forces (unused).

  The counterexample only shows that you need some injective map into the complement. It doesn't show you need mirror physics. So the result is a restatement of the hypothesis plus trivial arithmetic.
- **NOVELTY.** The doubling of the spectrum and gauge group, with twins of exactly equal mass, is the defining feature of mirror matter. It goes back to Lee–Yang and Kobzarev–Okun–Pomeranchuk, and Foot–Lew–Volkas build their model on the gauge group G_SM ⊗ G'_SM. One search ("mirror matter doubles particle spectrum and gauge group G×G' identical masses Foot Volkas") confirmed this from Foot's reviews and the Berezhiani papers.
- **Verdict:** not worth keeping. It is a definitional restatement dressed as a theorem, and one clause of the English claim says more than the Lean statement.

Sources:
- [Foot, Seven (and a half) reasons to believe in Mirror Matter (astro-ph/0102294)](https://arxiv.org/pdf/astro-ph/0102294)
- [Foot, Experimental implications of mirror matter-type dark matter (astro-ph/0309330)](https://arxiv.org/pdf/astro-ph/0309330)
- [Berezhiani et al., Unbroken versus broken mirror world (hep-ph/0006027)](https://ar5iv.arxiv.org/html/hep-ph/0006027)
- [Mirror matter – Wikipedia](https://Www.Wikipedia.org/wiki/Mirror_matter)
- [Positronium portal into hidden sector (1005.4802)](https://arxiv.org/pdf/1005.4802)
