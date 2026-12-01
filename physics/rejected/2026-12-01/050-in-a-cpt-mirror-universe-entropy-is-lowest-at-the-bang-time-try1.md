# In a CPT-mirror universe, entropy is lowest at the Bang, time's arrow reverses before it, and the pre-Bang baryon excess is the opposite of ours

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-universe-entropy-is-lowest-at-the-bang-time-try1.lean](050-in-a-cpt-mirror-universe-entropy-is-lowest-at-the-bang-time-try1.lean)

## Result
Assume the universe and its pre-Bang partner form a CPT-symmetric pair. Then four things hold for every conformal time τ, on both sides of the Bang:
1. **The Bang has the lowest entropy.** No moment before or after it has lower entropy.
2. **Time's arrow reverses before the Bang.** On the τ ≤ 0 branch, total entropy never increases as τ runs forward. Seen from our side, entropy grows away from the Bang in both directions.
3. **The scale factor is negative before the Bang.** The conformal scale factor a(τ) is strictly negative for every τ < 0. So the pre-Bang branch continues our expansion reflected by P/T. It is not a bounce.
4. **The baryon asymmetry flips sign.** Define the net baryon density B(τ) = Σ_s B_s n_s(τ). Then B(−τ) = −B(τ). If our side has a matter excess, the mirror side has an antimatter excess of exactly the same size at the mirrored time.

None of these four is assumed directly. The World assumes the second law only for τ ≥ 0, and it leaves the scale factor unconstrained for τ < 0.

## How it follows from the hypothesis
1. **Entropy before the Bang is antitone.** Take x ≤ y ≤ 0. Mirror symmetry gives S(x) = S(−x) and S(y) = S(−y). Since 0 ≤ −y ≤ −x, the second law on our side gives S(−y) ≤ S(−x). So S(y) ≤ S(x).
2. **Entropy is lowest at the Bang.** For τ ≥ 0, the second law on [0, ∞) gives S(0) ≤ S(τ). For τ < 0, mirror symmetry gives S(τ) = S(−τ), and −τ > 0, so again S(0) ≤ S(τ).
3. **Sign of the scale factor.** For τ < 0, oddness gives a(τ) = −a(−τ). Since −τ > 0, we know a(−τ) > 0. So a(τ) < 0.
4. **Baryon sign flip.** Expand B(−τ) = Σ_s B_s n_s(−τ).
   - The C part of the hypothesis turns this into Σ_s B_s n_{conj s}(τ).
   - The CPT field B_{conj s} = −B_s turns each term into −B_{conj s} n_{conj s}(τ).
   - Because conj is an involution, it is a bijection on species, so the sum can be re-indexed over t = conj s.
   - That gives −Σ_t B_t n_t(τ) = −B(τ).

## Why the hypothesis is needed
Take a world with the same single-species toy content, but with entropy S(τ) = τ. It satisfies every World axiom. That includes the second law on τ ≥ 0, because S is monotone there. But S(−1) = −1 < 0 = S(0), so the Bang is not the entropy minimum and the Result fails. Without the mirror relation, nothing ties the pre-Bang branch to the post-Bang one. Entropy, the scale factor and the baryon budget before the Bang can then be anything.

```lean
/-- Net baryon number density at conformal time τ: Σ_s B_s n_s(τ). -/
def netBaryon (w : World) (τ : ℝ) : ℝ :=
  ∑ s, (w.baryon s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0) ∧
  (∀ τ : ℝ, τ < 0 → w.a τ < 0) ∧
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The four Lean clauses match the four numbered English items. The surrounding claims go further than Result. "None of these four is assumed directly" is wrong in substance. The Hypothesis directly assumes that a is odd, that entropy is symmetric about τ = 0, and that density is C-mirrored. Each conclusion is one line of rewriting from those assumptions plus the World axioms. The English also overreaches in places. "It is not a bounce" and "the pre-Bang branch continues our expansion reflected by P/T" read physics into a(τ) < 0, which is only a sign statement about a function. "Antimatter excess of exactly the same size" talks about a matter excess, but Result only states that net baryon number is odd. Calling "time's arrow reverses" equal to "S is antitone on τ ≤ 0" is also a reading imposed on the math, not something the Lean shows. Since I'm unsure, the rule says answer NO.
- **FROM_WILD.** Result is a restatement of the hypothesis, not a consequence of it:
  - (3) is a(−τ) = −a(τ) combined with a_pos.
  - (1) and (2) are S(−τ) = S(τ) combined with second_law on [0, ∞).
  - (4) is the density mirror, then baryon_conj, then re-indexing a sum over an involution.
  
  None of this touches the parts of Boyle–Finn–Turok that are actually wild. Those are the CPT-invariant vacuum or quantum state selection, the analytic continuation through the Bang, and the 4.8×10⁸ GeV right-handed-neutrino dark matter. The mass, helicity, isNeutrino and isDarkMatter fields are never used. The "Why the hypothesis is needed" example only shows that the assumption isn't vacuous. It does not show that the assumption is doing real physical work.
- **NOVELTY.** The relation a(−τ) = −a(τ), the antimatter mirror universe running backward in time, and the arrow of time pointing away from the Bang are all the stated setup of arXiv:1803.08928 / PRL 121, 251301. They also appear in Turok's and Boyle's talk slides. The consequences here are the definitions that open the paper, not new results.
- **Verdict:** Not worth keeping. It is a tautological unpacking of the encoded hypothesis.
- **Search:** "Boyle Finn Turok CPT-symmetric universe scale factor odd conformal time a(-τ) = -a(τ) antimatter entropy arrow of time".

Sources:
- [arXiv:1803.08930 (CPT-Symmetric Universe, PRL)](https://arxiv.org/abs/1803.08930v2)
- [CPT-Symmetric Universe record (1803.08928)](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.1803.08928)
- [Manchester slides: a(−t) = −a(t), arrow of time](https://indico.hep.manchester.ac.uk/static/5326/contributions/402-15-0-slides)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [Physics World coverage](https://physicsworld.com/?p=76785)
- [arXiv:2109.06204 (follow-up)](https://arxiv.org/pdf/2109.06204v1)
