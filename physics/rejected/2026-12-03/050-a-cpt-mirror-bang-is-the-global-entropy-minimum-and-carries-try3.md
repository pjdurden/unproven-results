# A CPT-mirror Bang is the global entropy minimum and carries zero net baryon, lepton and helicity density

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-is-the-global-entropy-minimum-and-carries-try3.lean](050-a-cpt-mirror-bang-is-the-global-entropy-minimum-and-carries-try3.lean)

## Result
Assume a World satisfies the hypothesis. Then:

1. **Past Hypothesis.** The entropy at the Bang is the lowest value the entropy ever takes, over the whole history on both sides. Before the Bang, entropy rises as τ moves further into the past. So both branches have a thermodynamic arrow pointing away from the Bang. The World only assumes the second law for τ ≥ 0. The low-entropy Bang is not assumed; it follows.
2. **Charge flip.** Take any charge that changes sign under particle ↔ antiparticle exchange: baryon number, lepton number or helicity. Its net density before the Bang is the negative of its value at the mirrored time after the Bang. Suppose our universe has net baryon density B > 0 at conformal time τ. Then the pre-Bang universe has net baryon density −B at time −τ.
3. **Neutral Bang.** At the Bang, the net baryon, lepton and helicity densities are all exactly zero. This needs no continuity or smoothness assumption. So any baryon or lepton asymmetry we see now must have been produced after the Bang. It cannot be an initial condition.

## How it follows from the hypothesis
1. The second law holds on τ ≥ 0, and the third conjunct gives S(−τ) = S(τ). For τ < 0, S(τ) = S(−τ) ≥ S(0), because −τ > 0. So S(0) is a global minimum.
2. Take x ≤ y ≤ 0. Then 0 ≤ −y ≤ −x, so S(y) = S(−y) ≤ S(−x) = S(x). Entropy is therefore antitone on τ ≤ 0.
3. Let q be a C-odd charge, meaning q(conj s) = −q(s). By the second conjunct, the net density Q(−τ) = Σ_s q(s)·n_s(−τ) equals Σ_s q(s)·n_{conj s}(τ). Because conj is an involution, it is a bijection of the species. Reindexing the sum along it gives Σ_s q(conj s)·n_s(τ) = −Q(τ).
4. The CPT fields of the World make baryon number, lepton number and helicity C-odd. Their casts to ℝ are still C-odd, so step 3 applies to each of them.
5. Set τ = 0 in step 3. This gives Q(0) = −Q(0), so Q(0) = 0 for each of the three charges.

## Why the hypothesis is needed
A World only constrains entropy for τ ≥ 0. Take the toy universe with S(τ) = τ. It satisfies every World axiom, but S(−1) = −1 < 0 = S(0), so the Bang is not an entropy minimum. The theorem `needs` proves this. The World axioms also leave the pre-Bang densities completely free, so on their own they cannot force the net charges to vanish at τ = 0. Forcing that takes the C half of the mirror (the second conjunct) together with the involution reindexing.

```lean
/-- Net density of a species-additive charge `q` at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

/-- The Bang is the global entropy minimum, with entropy rising into the past before it;
the net baryon density before the Bang is minus its mirrored value after it; and the net
baryon, lepton and helicity densities all vanish at the Bang. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0) ∧
  (∀ τ : ℝ, netCharge w (fun s => (w.baryon s : ℝ)) (-τ)
      = - netCharge w (fun s => (w.baryon s : ℝ)) τ) ∧
  netCharge w (fun s => (w.baryon s : ℝ)) 0 = 0 ∧
  netCharge w (fun s => (w.lepton s : ℝ)) 0 = 0 ∧
  netCharge w (fun s => (w.helicity s : ℝ)) 0 = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English claims more than `Result` proves:
- Claim 2 says the charge flip holds for "any charge that changes sign": baryon, lepton and helicity. `Result` only proves the flip for baryon number. For lepton number and helicity it proves only that the net density is zero at τ = 0.
- "Any asymmetry we see now must have been produced after the Bang. It cannot be an initial condition" is a physics reading that `Result` does not contain.
- The English points to a theorem `needs` (the S(τ) = τ counterexample). That theorem is not in the Lean shown.

**From the wild part.** Every conjunct follows in a line or two from what was written into the formal `Hypothesis`. None of it depends on the physics in the wild claim.
- **Entropy.** The `Hypothesis` puts in by hand that entropy is even: S(−τ) = S(τ). Combined with the World's second law for τ ≥ 0, a global minimum at 0 and antitonicity for τ ≤ 0 follow immediately. So "the low-entropy Bang is not assumed; it follows" is misleading. The mirror symmetry of entropy is assumed directly, and that is essentially the conclusion.
- **Charges vanish at the Bang.** Setting τ = 0 in the density conjunct gives n_s(0) = n_{conj s}(0). Any charge that changes sign under conj then sums to zero at τ = 0. The fact that conj is an involution and swaps the sign of each charge comes from the World's modelling fields, not from the CPT-universe idea. The baryon flip is the same reindexing at general τ.
- **Unused parts.** The odd scale factor, masses, the neutrino and dark-matter labels, and the 4.8e8 GeV right-handed neutrino prediction are never used.

The result is therefore a restatement of the encoded symmetry plus a bijective reindexing of a finite sum. It does not test what is distinctive about Boyle–Finn–Turok: the selection of a unique vacuum, the analytic continuation through the Bang, and the stable ν_R as dark matter.

**Novelty.** In Boyle–Finn–Turok the pre-Bang epoch is the CPT image of the post-Bang one: a universe/anti-universe pair. Opposite charges on the two sides and arrows of time pointing away from the Bang are part of that construction. A Bang with zero net charge and minimum entropy follows directly from the reflection. The "Janus point" picture, with entropy rising in both directions from a minimum, is also standard (Carroll–Chen; Barbour–Koslowski–Mercati). I did not find a paper stating these exact conjuncts. They are immediate consequences of the published framework, so I count them as known rather than new.

Search: "Boyle Finn Turok CPT-symmetric universe entropy Big Bang arrow of time both directions baryon asymmetry".

Sources:
- [arXiv:1803.08928 (CPT-Symmetric Universe record)](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.1803.08928)
- [arXiv:1803.08930v2](https://arxiv.org/abs/1803.08930v2)
- [arXiv:1803.08930v1](https://arxiv.org/abs/1803.08930v1)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [Physics World coverage](https://physicsworld.com/?p=76785)
- [arXiv:2109.06204](https://arxiv.org/pdf/2109.06204v1)
- [arXiv:2002.07550](https://arxiv.org/pdf/2002.07550)
- [Manchester slides](https://indico.hep.manchester.ac.uk/static/5326/contributions/402-15-0-slides)
