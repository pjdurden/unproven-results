# A CPT-mirror Big Bang has minimum entropy and zero net baryon, lepton and helicity charge

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [050-a-cpt-mirror-big-bang-has-minimum-entropy-and-zero-net-baryo-try1.lean](050-a-cpt-mirror-big-bang-has-minimum-entropy-and-zero-net-baryo-try1.lean)

## Result
For every World satisfying the hypothesis:
1. The Bang has the lowest entropy in the whole history: for every conformal time τ, before or after the Bang, `entropy 0 ≤ entropy τ`.
2. Before the Bang, entropy is non-increasing in τ (`AntitoneOn` on τ ≤ 0). Its arrow of time points backward.
3. At the Bang, three density-weighted totals are exactly zero: net baryon number Σ_s B_s n_s(0), net lepton number Σ_s L_s n_s(0) and net helicity Σ_s h_s n_s(0).
4. Net baryon number is an odd function of conformal time, so n_B(−τ) = −n_B(τ). Whatever baryon excess we see today is matched by an equal antibaryon excess at the mirrored time before the Bang.

## How it follows from the hypothesis
1. **Charges flip sign under the mirror.** Take any per-species charge q that changes sign under conjugation, so q(conj s) = −q(s). Using the density clause, Σ_s q_s n_s(−τ) = Σ_s q_s n_{conj s}(τ). Each term equals g(conj s), where g(t) = −q_t n_t(τ). Because `conj` is an involution, it is a bijection of the species. Re-indexing the sum by this bijection (`Fintype.sum_bijective`) gives Σ_t g(t) = −Σ_t q_t n_t(τ). This is the lemma `netCharge_odd`.
2. **Charges vanish at the Bang.** Set τ = 0 in step 1. Since −0 = 0, the net charge Q(0) equals −Q(0), so Q(0) = 0. Baryon number, lepton number and helicity all flip sign under `conj`, so this applies to each of them. The ℚ and ℤ values are cast to ℝ.
3. **Entropy reflects.** Applying the entropy clause at −τ gives S(τ) = S(−τ).
4. **Entropy is smallest at the Bang.** For τ ≥ 0, the second law gives S(0) ≤ S(τ) directly. For τ < 0, step 3 gives S(τ) = S(−τ), and since −τ > 0 the second law gives S(0) ≤ S(−τ).
5. **Entropy runs backward before the Bang.** Take x ≤ y ≤ 0. By step 3, S(x) = S(−x) and S(y) = S(−y). Since 0 ≤ −y ≤ −x, the second law gives S(−y) ≤ S(−x), so S(y) ≤ S(x).

## Why the hypothesis is needed
Without the mirror clauses, World does not limit what happens before the Bang. The world `wArrow` is the toy `wSym` with entropy S(τ) = τ. This is monotone, so the second law holds on τ ≥ 0, but S(−1) = −1 < 0 = S(0). The Bang is then not the entropy minimum and Result fails. The charge clauses depend on the hypothesis in the same way: World allows any baryon, lepton or helicity assignment and any densities at τ = 0, so a nonzero net charge at the Bang is allowed unless the C-mirror forces it to zero.

```lean
/-- density-weighted net charge carried by all species at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0) ∧
  netCharge w (fun s => (w.baryon s : ℝ)) 0 = 0 ∧
  netCharge w (fun s => (w.lepton s : ℝ)) 0 = 0 ∧
  netCharge w (fun s => (w.helicity s : ℝ)) 0 = 0 ∧
  (∀ τ : ℝ, netCharge w (fun s => (w.baryon s : ℝ)) (-τ)
      = - netCharge w (fun s => (w.baryon s : ℝ)) τ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English and Result line up one to one. Entropy is minimal at τ=0, which is conjunct 1. It is antitone on τ≤0, which is conjunct 2. Net baryon, lepton and helicity charge are each zero at the Bang, which are conjuncts 3 to 5. Net baryon charge is odd in τ, which is conjunct 6. The phrase "lowest entropy" matches ≤, since the claim does not say "strictly lowest". The gloss "matched by an equal antibaryon excess at the mirrored time" is a fair reading of conjunct 6.
- **FROM_WILD:** The proof rests on symmetry clauses that the Lean `Hypothesis` puts in by hand, not on any physics.
  - **Entropy:** the hypothesis states S(−τ)=S(τ) directly. Add the second law from the modelling assumptions, and conjuncts 1–2 follow from elementary facts about even functions that are monotone on [0,∞). The physics claim that the arrow of time reverses has been encoded as an axiom, not derived.
  - **Charges:** the density clause at τ=0 says n_s(0)=n_{conj s}(0), so the state at the Bang is C-symmetric by assumption. Pair that with the modelling fields q(conj s)=−q(s) and the zeros at τ=0 come from reindexing a sum over a finite involution, with Q(0)=−Q(0). Baryon oddness in τ uses the same reindexing.
  - **Mostly restatement:** the Result restates the hypothesis's own symmetry ansatz. The new content is a sum over an involution and "even plus monotone on one side implies a minimum at 0".
  - **Unused parts:** the scale-factor clause a(−τ)=−a(τ) is never used. Neither are any of the wild consequences: the 4.8e8 GeV right-handed-neutrino dark matter, the unique CPT-selected vacuum, and the neutrino-sector predictions. The `wArrow` counterexample only shows that the symmetry clause is logically needed. It does not show the result has physical depth.
- **NOVELTY:** Boyle–Finn–Turok state the same points themselves. Their paper says the thermodynamic arrow points away from the bang in both directions, and that the pre- and post-bang epochs form a universe/anti-universe pair, so the CPT-mirror state is C-neutral overall. The 2021 follow-up by Boyle and Turok also presents the two-sided arrow of time as an explanation. Search used: "Boyle Finn Turok CPT-symmetric universe entropy arrow of time reversed before Big Bang baryon number".
- **Verdict:** Not worth keeping. It is a tautological unpacking of an imposed symmetry, and the result is already in the source paper.

Sources:
- [arXiv:1803.08928 (alphaxiv)](https://alphaxiv.org/abs/1803.08928)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [arXiv:2109.06204 (Boyle & Turok, Two-Sheeted Universe, Analyticity and the Arrow of Time)](https://www.arxiv.org/abs/2109.06204)
- [arXiv:2002.07550 (CPT Symmetry in Projective de Sitter Universes)](https://arxiv.org/pdf/2002.07550)
