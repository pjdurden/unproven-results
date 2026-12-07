# A CPT-mirror Bang has zero net baryon and lepton number and is the universe's entropy minimum

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean](050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean)

## Result
Suppose a universe and its pre-Bang partner form a CPT-symmetric pair. Then three things follow.

1. **Opposite charge on the other side.** Define the net baryon density at conformal time τ as the sum over species of baryon number times number density. The net baryon density at time -τ is exactly the negative of the net baryon density at time τ. The same holds for lepton number. So whatever asymmetry our universe has, the pre-Bang universe has the reverse.
2. **A neutral Bang.** At the Bang itself (τ = 0), both the net baryon density and the net lepton density are exactly zero.
3. **The Bang is the entropy minimum.** For every τ, the entropy at τ is at least the entropy at the Bang. Before the Bang, entropy is antitone (non-increasing as τ increases toward 0). So the Bang is a global minimum of entropy, and on the far side the arrow of time points backward.

The World only assumes the second law for τ ≥ 0. The low-entropy "past hypothesis" for the whole of time is therefore an output here, not an input.

## How it follows from the hypothesis
1. Fix a charge q (baryon or lepton number) with q(conj s) = -q(s). By the density part of the hypothesis, each term q(s)·n_s(-τ) equals q(s)·n_{conj s}(τ). Using the charge flip, this equals -(q(conj s)·n_{conj s}(τ)).
2. Since conj is an involution, it is a bijection on species. Reindexing the sum by conj gives Σ_s q(conj s)·n_{conj s}(τ) = Σ_s q(s)·n_s(τ). Together with step 1, the net charge at -τ is minus the net charge at τ.
3. At τ = 0 we have -0 = 0, so the net charge Q satisfies Q(0) = -Q(0), which means Q(0) = 0.
4. Entropy for τ ≥ 0: the second law gives S(0) ≤ S(τ). Entropy for τ < 0: we have 0 ≤ -τ, so the second law gives S(0) ≤ S(-τ). By mirror symmetry S(-τ) = S(τ), so S(0) ≤ S(τ).
5. Antitone before the Bang: take x ≤ y ≤ 0. Then 0 ≤ -y ≤ -x, so the second law gives S(-y) ≤ S(-x). Mirror symmetry turns this into S(y) ≤ S(x).

## Why the hypothesis is needed
Without the mirror condition, the World constrains entropy only after the Bang. Take the CPT-symmetric toy universe and change only its entropy to S(τ) = τ. This still satisfies the second law on τ ≥ 0, but S(-1) = -1 < 0 = S(0). So the Bang is not the entropy minimum and the Result fails. In the same way, the charge statements need the C-part of the hypothesis to tie densities before the Bang to antiparticle densities after it.

```lean
/-- Net density of a conserved additive charge `q` (e.g. baryon or lepton number) at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netCharge w w.baryon (-τ) = - netCharge w w.baryon τ) ∧
  (∀ τ : ℝ, netCharge w w.lepton (-τ) = - netCharge w w.lepton τ) ∧
  netCharge w w.baryon 0 = 0 ∧
  netCharge w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Points 1 to 3 of the English summary do match `Result`: the net baryon and lepton densities are odd in τ and zero at τ = 0, S(0) ≤ S(τ) for every τ, and entropy is antitone on τ ≤ 0. Two claims go beyond `Result`:
  - It says the low-entropy past hypothesis is "an output, not an input." It isn't. `Result` only shows that S is smallest at τ = 0 relative to other times. It says nothing about the entropy at the Bang being low in absolute terms, which is the actual content of the past hypothesis. Worse, the mirror condition S(−τ) = S(τ) is assumed in `Hypothesis`, so the "arrow points backward" conclusion was put in by hand.
  - "Zero net baryon and lepton number" is stated as a physical fact about the Bang. At τ = 0 the scale factor is 0, where densities are physically singular. In the formal model, `density` there is just an arbitrary nonnegative number.
- **FROM_WILD.** `Hypothesis` was written as exactly the symmetries the Result needs. The density condition n_s(−τ) = n_{conj s}(τ), together with the charge flips that `World` already requires, gives odd net charge after one reindexing by the involution. Q(0) = −Q(0) then forces Q(0) = 0. The entropy condition S(−τ) = S(τ), plus the second law on τ ≥ 0 (also in `World`), gives the minimum and the antitone part by a change of sign. None of this uses anything specific to the BFT model:
  - no CPT-invariant vacuum selection;
  - no analytic continuation through the Bang;
  - no right-handed-neutrino dark matter.
  The part about the scale factor being odd isn't used at all. The Result is any symmetric/odd function under an involution, relabelled as cosmology. That counts as a restatement or trivial corollary, not something derived from the wild part.
- **Novelty.** BFT (PRL 2018) already describes the pre-bang/post-bang universe/anti-universe pair, and the opposite matter content on the other side is built into that picture. The PRL abstract presents CPT symmetry as giving a new interpretation of the baryon asymmetry. The longer paper discusses the origin of the matter–antimatter asymmetry only briefly. Entropy growing away from the Bang in both directions is the standard reading of two-arrow, Janus-point style models. My one search didn't turn up a source stating the entropy point explicitly for BFT, so that is from background knowledge. Nothing here is new.
- **Verdict:** not worth keeping. The English oversells it, and the formal content is the hypothesis's own symmetry assumptions summed over species.

Sources:
- [arXiv:1803.08928 – CPT-Symmetric Universe (PRL)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [arXiv:1803.08930 (Annals of Physics companion)](https://arxiv.org/abs/1803.08930v2)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [arXiv:2002.07550 – CPT Symmetry in Projective de Sitter Universes](https://arxiv.org/pdf/2002.07550)
