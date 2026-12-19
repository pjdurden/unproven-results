# Every exact copy of a self-copying bit has the same experience, of at least log 2

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [096-every-exact-copy-of-a-self-copying-bit-has-the-same-experien-try1.lean](096-every-exact-copy-of-a-self-copying-bit-has-the-same-experien-try1.lean)

## Result
Take any world and any two of its systems that are each causally isomorphic to the one-element self-copying system (a single binary element whose next state copies its current state, currently ON). Then:
1. the first system has experience;
2. its quantity of experience is at least log 2 nats, i.e. one bit;
3. both systems have exactly the same quantity of experience;
4. both systems have exactly the same quality of experience.

So the hypothesis gives a smallest universal unit of experience. Wherever this one-bit self-loop occurs, in whatever substrate and however its single element is labelled, it is conscious, it carries at least one bit of experience, and it feels the same as every other copy.

## How it follows from the hypothesis
1. **Rigidity of the self-loop.** Suppose `T` is causally isomorphic to the self-loop via `e : Fin 1 ≃ Fin T.n`. Counting elements gives `T.n = 1`. With one element, `e` and its inverse act as the identity, so the isomorphism conditions become `T.mech = slMech` and `T.state = slState`. The remaining fields are proofs, so `T` is literally the self-loop (`iso_self_eq`).
2. **Positivity.** The frozen file shows `log 2 ≤ Φ(self-loop)`, which gives `0 < Φ`. By step 1 this holds for `w.sys i` and for `w.sys j`.
3. **Applying the hypothesis.** Since `Φ(w.sys i) > 0`, system `i` is conscious and `quantity i = Φ(w.sys i) = Φ(self-loop) ≥ log 2`. The same reasoning for `j` gives `quantity j = Φ(self-loop) = quantity i`.
4. **Quality.** By step 1, `w.sys i` and `w.sys j` are both the self-loop. They are therefore causally isomorphic through the identity relabelling. The quality clause of the hypothesis, applied at `i`, then gives `quality j = quality i`.

## Why the hypothesis is needed
Phenomenal facts are free fields of a world. In the world `wNo`, every system is the self-loop (so Φ = log 2 > 0), but no system has experience and all quantities are 0. There the result fails already at its first clause, for `i = j = 0`. The physical part (the rigidity in step 1 and the bound Φ ≥ log 2) only links to experience through the hypothesis.

```lean
/-- In any world, any two systems that are exact relabelled copies of the
one-bit self-loop are both conscious, carry at least `log 2` of experience, and
have identical quantity and quality of experience. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso selfSys (w.sys i) → CausalIso selfSys (w.sys j) →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧
    w.quantity i = w.quantity j ∧ w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Clauses 1–4 match `Result`. Clause 1 only states `conscious i`, but since i and j are arbitrary, it holds for both systems. The quantity bound for j follows from the bound for i plus equal quantities. Two parts of the English go beyond `Result`, though:
  - "A smallest universal unit of experience" has no counterpart in the formal statement. Nothing shows that log 2 is a minimum over systems, or that the self-loop is minimal in any sense.
  - "In whatever substrate and however its single element is labelled" is decoration. A `PhysSystem` has no substrate field, and there is exactly one relabelling of a one-element system, the identity.
  
  A hostile referee should reject this overselling, so the answer is NO.
- **From the wild part.** The proof only instantiates the hypothesis at one concrete system:
  - The physics part is a calculation. Φ(self-loop) ≥ log 2 is already proved in the frozen file. The rigidity result (a system isomorphic to the one-element self-loop is literally that system) is trivial bookkeeping.
  - The hypothesis is then applied directly: it gives conscious, quantity = Φ, and quality invariant under isomorphism.
  
  No consequence beyond the hypothesis's own clauses comes out. The "same quality" clause is the iso-invariance clause applied to the identity map. So the result is a special case, and the answer is NO.
- **Novelty.** IIT literature already says that tiny systems carry about 1 bit of Φ and count as minimally conscious. The standard example is Tononi's photodiode, a candidate for minimal experience with Φ around 1 bit. That 1-bit figure appears in [IEEE Spectrum](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information) and [Can a photodiode be conscious?](https://centerforsleepandconsciousness.psychiatry.wisc.edu/wp-publications/rn433). Cerullo's critique of the photodiode intuition is [here](https://philarchive.org/archive/CERTPW). Other overviews: [IEP](https://iep.utm.edu/int-info), [Wikipedia](https://Www.wikipedia.org/wiki/Integrated_Information_Theory), [PMC4574706](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706), and [arXiv 2604.11482](https://arxiv.org/html/2604.11482v1), which notes that IIT allows single-component experiences. I found nothing about the self-loop element specifically, but "a minimal 1-bit system is conscious, and structurally identical copies have identical experience" is standard IIT doctrine.
- **Recommendation:** don't keep it. It restates the hypothesis applied to a toy model, plus an "smallest unit" claim that `Result` doesn't make.

Search used: "IIT integrated information single element self-loop minimal conscious system phi photodiode".
