# With proton decay, no mix of baryon number and electric charge is conserved

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [067-with-proton-decay-no-mix-of-baryon-number-and-electric-charg-try2.lean](067-with-proton-decay-no-mix-of-baryon-number-and-electric-charg-try2.lean)

## Result
Take a world where protons decay and break baryon number. Look at any additive quantum number of the form X = a·B + c·Q, where B is baryon number, Q is electric charge, and a, c are rational. Suppose X is conserved in every open decay of every species. Then a = 0. So the only conserved quantities built from baryon number and electric charge are multiples of electric charge alone. Mixing in some electric charge cannot rescue baryon number as a conservation law.

## How it follows from the hypothesis
1. The hypothesis gives an open proton channel F with positive rate whose total baryon number is not 1, that is, not B(p).
2. X is additive, so its total over F is a·B(F) + c·Q(F), where B(F) and Q(F) are the totals over the products (lemma `lin`, by induction on the multiset).
3. The decay has positive rate, so the modelling assumption of charge conservation gives Q(F) = Q(p) = 1.
4. If X is conserved in this decay, then a·B(F) + c = a·1 + c. This gives a·(B(F) − 1) = 0.
5. B(F) ≠ 1 by the baryon violation in step 1, so a = 0.

## Why the hypothesis is needed
In `exWorld 0` nothing decays, so every quantum number is conserved. Baryon number itself (a = 1, c = 0) is then a conserved charge with a nonzero baryon coefficient, and the Result fails. The baryon-violating proton channel is used directly, in step 5. Charge conservation alone gives no constraint on a.

```lean
/-- An additive quantum number `X` is conserved if every open decay preserves its total. -/
def conserved (w : World) (X : Fin w.n → ℚ) : Prop :=
  ∀ a F, 0 < w.rate a F → (F.map X).sum = X a

/-- Every conserved quantum number of the form a·(baryon number) + c·(charge) has a = 0. -/
def Result (w : World) : Prop :=
  ∀ a c : ℚ, conserved w (fun i => a * w.baryon i + c * (w.charge i : ℚ)) → a = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Result. The Result says that whenever a·B + c·Q is conserved, a = 0, so any conserved quantity of that form is a multiple of Q. The English says exactly this and nothing more. One small point: the English framing, "a world where protons decay", suggests the decay part matters. The proof never uses the first conjunct (survival → 0 / every proton eventually decays). It only uses the existence of one baryon-violating proton channel.
- **From wild: no.** This is trivial linear algebra, a near-restatement of the hypothesis.
  - The modelling assumption `charge_cons` already makes Q conserved. The hypothesis supplies one open channel with ΔB ≠ 0.
  - Conservation of aB + cQ on that channel gives aΔB + cΔQ = aΔB = 0, so a = 0. That is all the argument does. It turns "B is not conserved" into "B is not conserved even after adding something already conserved".
  - The "every proton decays" claim is decorative here. Only the existential witness from the second conjunct is used. Nothing about stars or matter being temporary appears, and no physical consequence is derived.
  - The real physics question is which combinations of B and L stay conserved, for example B − L in SU(5)/SO(10) dimension-6 operators. The model has no lepton number, so it can't even ask that question. The aB + cQ question is empty by construction.
- **Novelty: known.** That a quantity which is violated stays violated after adding a conserved charge is textbook, and the literature only discusses non-trivial conserved combinations like B − L. Searched "proton decay baryon number violation conserved combination B-L electric charge". Relevant sources:
  - [Babu–Mohapatra, arXiv:1207.5771](https://arxiv.org/pdf/1207.5771)
  - [Proton decay review, arXiv:2306.02401](https://arxiv.org/pdf/2306.02401)
  - [Wikipedia: Proton decay](https://en.wikipedia.com/wiki/Proton_decay)
  - [Grand Unification and B & L Conservation, hep-ph/9808465](https://arxiv.org/pdf/hep-ph/9808465)
- **Verdict:** Not worth keeping. The result is a one-line algebraic consequence of a modelling assumption plus the instantiated witness, with no physical content.
