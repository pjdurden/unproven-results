# Proton decay rules out every conserved mixture of baryon number and electric charge

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [067-proton-decay-rules-out-every-conserved-mixture-of-baryon-num-try2.lean](067-proton-decay-rules-out-every-conserved-mixture-of-baryon-num-try2.lean)

## Result
In any world where the proton decays, no quantity of the form a·B + b·Q is conserved by every open decay, where B is baryon number, Q is electric charge, a and b are rationals and a ≠ 0. For every such pair (a, b) there is an open decay channel x → F whose products carry a different total of a·B + b·Q than the parent x.

The physical point is this. You might try to rescue proton stability with a modified "baryon-like" charge such as B − Q, B + 3Q, or any other rational combination in which B appears. Once the proton is seen to violate baryon number, none of these can be an exact symmetry. The reason is that electric charge is conserved, so all of the violation in B passes into the combination.

## How it follows from the hypothesis
1. From the hypothesis, take a proton channel F with positive rate whose total baryon number differs from B(p) = 1. The survival conjunct is not used.
2. Fix rationals a ≠ 0 and b. Choose the parent x = p and the channel F.
3. The total is additive over a multiset, so Σ_F (a·B + b·Q) = a·Σ_F B + b·Σ_F Q (lemma `lin_sum`, proved by induction on F).
4. Charge conservation on this open channel gives Σ_F Q = Q(p) = 1. So if a·B + b·Q were conserved here, a·Σ_F B + b = a·1 + b.
5. This rearranges to a·(Σ_F B − 1) = 0. Since a ≠ 0, Σ_F B = 1 = B(p), which contradicts baryon violation.

## Why the hypothesis is needed
The baryon-violation conjunct is the only thing that makes the combination fail to be conserved. Charge conservation just carries that violation into every combination with a ≠ 0. A baryon-conserving proton decay (if one existed) would conserve every a·B + b·Q, because it conserves both B and Q, so Result would fail. In the world `exWorld 0`, where no decays are open, every combination is trivially conserved, so Result fails there too (`needs`). Result therefore does not follow from the modelling axioms alone.

```lean
/-- No rational combination a·(baryon number) + b·(electric charge) with a ≠ 0 is conserved
by all open decays: for each such combination some open channel changes it. -/
def Result (w : World) : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ x : Fin w.n, ∃ F : Multiset (Fin w.n), 0 < w.rate x F ∧
    (F.map (fun i => a * w.baryon i + b * (w.charge i : ℚ))).sum
      ≠ a * w.baryon x + b * (w.charge x : ℚ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Recommendation: discard this result.

**Match.** The English claim says the same thing as `Result`: for every rational a ≠ 0 and any b, some open decay changes a·B + b·Q. It does not claim more than that. The extra physics talk (about "rescuing" proton stability with B − Q and similar) only describes the result and adds nothing to it.

**From the wild part.** No. The proof plugs in the hypothesis's own witness directly: the parent is the proton and the channel is the B-violating one that the second conjunct hands over. After that it only uses the modelling axiom `charge_cons` and simple algebra: a(ΣB − 1) = 0 with a ≠ 0 gives ΣB = 1, which contradicts the witness. The survival conjunct, which is the "every proton eventually decays" part, is never used. So the result is just the statement "B is violated and Q is conserved, so every combination with a ≠ 0 is violated." Linear algebra does all the work; the hypothesis is used once as a plug-in. Write the conserved quantities as vectors in span{B, Q}: since Q is conserved, a·B + b·Q is conserved exactly when B is. The `needs` check only shows the hypothesis can't be dropped. It doesn't show the result says anything new about it.

**Novelty.** Known. It is standard that electric charge is conserved in every proton-decay channel, and that the only "baryon-like" quantity that can survive in grand unified theories is one involving lepton number, B − L. Combinations of B with Q can never protect the proton when Q is exact, and that is too obvious to have its own paper. The toy model has no lepton number, so it can't even express the physically interesting question of whether B − L is conserved, which is what the B−L-violating-modes literature studies. Search: "proton decay baryon number violation conserved combination B-L electric charge linear combination". Sources:
- [Proton decay (Wikipedia)](https://en.wikipedia.com/wiki/Proton_decay)
- [Babu & Mohapatra, B−L violating proton decay modes in SO(10), arXiv:1207.5771](https://arxiv.org/pdf/1207.5771)
- [Proton decay review, arXiv:2306.02401](https://arxiv.org/pdf/2306.02401)
- [Introduction to EFTs, arXiv:1804.05863](https://arxiv.org/pdf/1804.05863)
