# The body shaping the outer orbits was once braked by third-body forces

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-was-once-braked-by-third-b-try2.lean](100-the-body-shaping-the-outer-orbits-was-once-braked-by-third-b-try2.lean)

## Result

Some unseen body shapes the outer orbits, and at some moment strictly between the Sun's birth and now, the forces on it from everything except the Sun did negative work on its orbit around the Sun. "Everything except the Sun" means the known planets, the stars and the Galaxy, plus the direct and indirect pulls of the other unseen bodies. Written out, the body's heliocentric velocity v and this perturbing acceleration P satisfy v · P < 0 at that moment.

The Sun and the body alone can never capture it. Capture needs a third party that takes orbital energy away.

## How it follows from the hypothesis

1. **The body's acceleration splits into two parts.** Newton's law for unseen body j (`BodiesObey`) gives an acceleration of `testAcc (univ.erase j) − G m_j pull(x)`. Expanding `testAcc` gives exactly −G(M_sun + m_j) x/|x|³ + P(t), where P is the known field plus the direct and indirect terms of the other unseen bodies (lemma `acc_eq`).
2. **The body stays away from the Sun.** The Sun's position 0 is always in the occupied set, and the body never enters that set, so its position x(t) is never zero.
3. **The two-body energy changes at a simple rate.** Take E = |v|²/2 − μ/|x| with μ = G(M_sun + m_j). Differentiate |v|², write |x| as √(|x|²) and differentiate it, then take the inverse. With the acceleration from step 1, the central term cancels exactly and dE/dt = v · P (lemma `energy_deriv_gen`). This holds at every time in [sunBirth, now].
4. **The hypothesis supplies a capture.** It says the shaping body j was captured: there are times sunBirth ≤ s < t_c ≤ now with E(s) > 0 and E(t_c) < 0.
5. **The mean value theorem finishes the argument.** E is differentiable, so it is continuous on [s, t_c]. Apply the mean value theorem on [s, t_c]: some c in (s, t_c) has dE/dt(c) = (E(t_c) − E(s))/(t_c − s) < 0. By step 3, v · P < 0 at c, and c lies in (sunBirth, now).

## Why the hypothesis is needed

Nothing in the setup forces an unseen body to have shaped anything, or to have lost orbital energy. In the world `eW` there are no unseen bodies, so no body shapes the orbits and Result fails.

The physics comes from the capture part of the claim. A Planet Nine that formed around the Sun and was always bound needs no energy loss. Its two-body energy can stay negative with no moment of negative work. A primordial black hole, by contrast, formed in the radiation era before the Sun existed, so it can only be bound now if it was captured. The dynamics then force a time when third bodies braked it.

```lean
/-- Acceleration on unseen body `j` from everything except the Sun and `j` itself:
the known field plus the direct and indirect pulls of the other unseen bodies. -/
def Setting.perturb (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.known t (h.bpos j t) +
    ∑ i ∈ Finset.univ.erase j,
      (S.G * S.mass i) • (pull (h.bpos i t - h.bpos j t) - pull (h.bpos i t))

def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧ ∃ t ∈ Set.Ioo w.S.sunBirth w.S.now,
    inner ℝ (w.actual.bvel j t) (w.S.perturb w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English Result says what `Result` says. Some body j `Shapes` the orbits, and at some time t in (sunBirth, now) we have v_j · P_j < 0. Here P_j is the known field plus the direct and indirect pulls of the other unseen bodies, which is what `perturb` encodes. "Braked" and "negative work" are fair readings of v·P < 0 at one instant. The derivation section adds one claim that `Result` does not state: "the Sun and the body alone can never capture it." That claim is the reason behind the result, not the result itself, so I did not count it against the match.

- **FROM_WILD.** The proof uses only `Shapes` (to pick j) and `Captured`, which supplies E(s) > 0 > E(t_c). Everything else is standard mathematics:
  - the identity dE/dt = v·P, i.e. how the two-body Kepler energy changes under any perturbing force;
  - the mean value theorem.
  
  `IsBlackHole`, `IsPrimordial` and `FewEarthMasses` are never used. Those are the actual wild content of hypothesis #100. Replace "primordial black hole" with "rogue ice giant" or "captured brown dwarf" and the same theorem holds. The English text says primordiality *forces* capture, but the Lean never derives this: `Captured` is a separate conjunct that is simply assumed. Primordiality also could not force capture in this model, because nothing ties `formed`/`radEnd` to the orbit. So the result rests only on the assumed capture, and it is a corollary of a textbook fact: there is no permanent capture in the two-body problem without a third body or dissipation. This is the classical result going back to Chazy, and the reason every Planet Nine capture study is an N-body cluster calculation. The `Shapes` conjunct is used only to name j.

- **NOVELTY.** Capture needing third-body energy removal is classical celestial mechanics. Planet Nine capture specifically is modelled through encounters in the Sun's birth cluster:
  - Parker, Lichtenberg & Quanz 2017, "Was Planet 9 captured in the Sun's natal star-forming region?" (https://arxiv.org/abs/1709.00418), which finds only 1–6% capture efficiency for free-floating planets;
  - Li & Adams 2016, a cross-section study of capture and survival (https://arxiv.org/pdf/1602.08496), which gives capture optical depths;
  - Scholtz & Unwin themselves (https://arxiv.org/abs/1909.11090), who build on the capture scenario.
  
  None of these is needed to see that the statement is known. It is the energy-perturbation identity plus the mean value theorem. My one search did not turn up a paper stating the "v·P < 0 at some instant" form word for word. It is still not novel, because it follows directly from those two textbook steps.

- **Verdict:** not worth keeping. The formal result is decorative with respect to the wild hypothesis and would hold for any captured perturber.

Sources:
- [Parker et al. 2017, arXiv:1709.00418](https://arxiv.org/abs/1709.00418v1)
- [ADS: Was Planet 9 captured in the Sun's natal star-forming region?](https://ui.adsabs.harvard.edu/abs/2017MNRAS.472L..75P)
- [Interaction Cross Sections and Survival Rates for Planet Nine, arXiv:1602.08496](https://arxiv.org/pdf/1602.08496)
- [Scholtz & Unwin, arXiv:1909.11090](https://arxiv.org/abs/1909.11090)
