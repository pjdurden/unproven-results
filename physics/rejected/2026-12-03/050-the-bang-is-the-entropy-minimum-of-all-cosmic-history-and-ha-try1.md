# The Bang is the entropy minimum of all cosmic history and has zero net baryon and lepton number

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [050-the-bang-is-the-entropy-minimum-of-all-cosmic-history-and-ha-try1.lean](050-the-bang-is-the-entropy-minimum-of-all-cosmic-history-and-ha-try1.lean)

## Result
In any world satisfying the hypothesis:
1. The total entropy is smallest at the Bang. For every conformal time τ, before or after the Bang, `entropy 0 ≤ entropy τ`. So time's arrow points away from the Bang on both sides.
2. The net baryon number density `B(τ) = Σ_s baryon(s) · density(s, τ)` is odd in conformal time: `B(-τ) = -B(τ)`. Any matter excess on our side shows up as an equal antimatter excess at the mirrored time on the other side.
3. At the Bang itself the net baryon density and the net lepton density are both exactly zero.

## How it follows from the hypothesis
1. **Charge reflection lemma (`charge_odd`).** Take any species charge `q` that flips sign under `conj`. The hypothesis gives `density(s, -τ) = density(conj s, τ)`. Because `conj` is an involution, `q s = -q(conj s)`, so each term `q(s)·density(s, -τ)` equals `-(q(conj s)·density(conj s, τ))`.
2. `conj` is an involution, so it is a bijection of the species. Reindexing the sum along it (`Fintype.sum_bijective`) gives `Σ q·density(·, -τ) = -Σ q·density(·, τ)`.
3. Baryon number and lepton number both flip under `conj` (fields of World). Applying the lemma to baryon number gives `B(-τ) = -B(τ)`, and likewise for lepton number.
4. Setting τ = 0 gives `B(0) = -B(0)`, so `B(0) = 0`. The same holds for lepton number.
5. **Entropy.** If τ ≥ 0, the second law on our side gives `entropy 0 ≤ entropy τ`. If τ < 0, the hypothesis gives `entropy τ = entropy(-τ)`. Since -τ > 0, the second law again gives `entropy 0 ≤ entropy(-τ)`.

## Why the hypothesis is needed
The World only imposes the second law for τ ≥ 0 and says nothing about the branch before the Bang. The world `wArrow` takes the toy universe and sets `entropy(τ) = τ`. That is monotone on `[0, ∞)`, so it is a valid World, but `entropy(-1) = -1 < 0 = entropy(0)`. The Bang is then not the entropy minimum, and Result fails. Similarly, without the density mirror, nothing forces the net baryon density to be odd or to vanish at τ = 0.

```lean
/-- Net baryon number density at conformal time τ. -/
def netBaryon (w : World) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (w.baryon s : ℝ) * w.density s τ

/-- Net lepton number density at conformal time τ. -/
def netLepton (w : World) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (w.lepton s : ℝ) * w.density s τ

/-- The Bang is the global entropy minimum, net baryon number is odd in conformal time,
and net baryon and lepton numbers vanish at the Bang. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ) ∧
  netBaryon w 0 = 0 ∧
  netLepton w 0 = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three numbered claims in the English (entropy is smallest at the Bang, B(−τ) = −B(τ), and B(0) = L(0) = 0) are the four conjuncts of `Result`. Two phrases go slightly beyond it. "Time's arrow points away from the Bang on both sides" claims entropy keeps growing away from the Bang, but `Result` only says entropy 0 ≤ entropy τ. Monotone decrease for τ < 0 does follow from the hypothesis plus the second law, but `Result` doesn't state it. "Equal antimatter excess at the mirrored time" is just a way of reading oddness. I count both as commentary, not added claims, so YES, with that caveat.
- **FROM_WILD.** The hypothesis isn't the physics of Boyle–Finn–Turok. It writes the CPT mirror in by hand as three exact equations: a is odd, density(s, −τ) = density(conj s, τ), and entropy is even. `Result` is what you get by plugging those in:
  - Entropy: the second law on τ ≥ 0 plus the even entropy conjunct gives the global minimum immediately. The `wArrow` "necessity" argument only shows that the conjunct you assumed is needed, which is circular.
  - Baryon and lepton number: a charge that flips sign under conj, summed over a density that is mirrored under conj, is odd in τ. That is a reindexing of a finite sum, and odd functions vanish at 0.
  - The conjunct that actually distinguishes the model geometrically (a is odd, i.e. analytic continuation through the Bang) is never used. Neither is anything about neutrinos, dark matter, the 4.8e8 GeV mass, the vacuum-selection argument or the Z₂ symmetry.

  So `Result` is the stipulated symmetry restated for entropy and for conj-odd charges, which is a NO.
- **NOVELTY.** The BFT papers' headline is that the universe as a whole doesn't violate CPT, which implies net baryon and lepton number vanish across the pair, and they offer a CPT-based interpretation of the baryon asymmetry. My one search didn't find an explicit statement that entropy is minimal at the Bang. Even so, a two-sided arrow of time with entropy lowest at the Bang is the standard picture in two-sided "mirror" or "Janus" universe models such as Carroll–Chen and Barbour–Koslowski–Mercati. I didn't search for those this time. Nothing here goes beyond what the source papers state or directly imply.
- **Verdict:** not worth keeping. It's a correct but empty corollary of a hand-written symmetry assumption.

Sources:
- [arXiv:1803.08928 ,  CPT-Symmetric Universe](https://alphaxiv.org/abs/1803.08928)
- [PRL abstract (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:1803.08930 ,  The Big Bang, CPT, and neutrino dark matter](https://arxiv.org/abs/1803.08930v2)
- [Licata et al., arXiv:2002.07550](https://arxiv.org/pdf/2002.07550)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
