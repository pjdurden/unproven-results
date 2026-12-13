# A composite quark or lepton needs a fractional sub-charge or internal charge cancellation

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [069-a-composite-quark-or-lepton-needs-a-fractional-sub-charge-or-try2.lean](069-a-composite-quark-or-lepton-needs-a-fractional-sub-charge-or-try2.lean)

## Result
Assume the preon hypothesis holds. Then every quark and lepton with charge Q satisfies at least one of these:
- (a) it contains a basic constituent whose charge has magnitude at most |Q|/2;
- (b) it contains two constituents of opposite electric charge, one positive and one negative.

What this means for each particle:
- **Electron:** it must contain a constituent with at most half the electron's charge, or charges of both signs that partly cancel.
- **Neutrino:** it must contain a constituent with exactly zero charge, or charges of both signs.
- **Up quark:** it must contain a constituent with |q| ≤ 1/3, or charges of both signs.
- **Down quark:** it must contain a constituent with |q| ≤ 1/6, or charges of both signs.

## How it follows from the hypothesis
1. **Lemma `charge_split`.** Take any multiset of rationals with at least two elements. Then either some element x has |x| ≤ |sum|/2, or the multiset has both a negative and a positive element. The proof:
   1. Write the multiset as a + b + rest.
   2. Suppose no two elements have opposite signs. Then all elements share one sign. `sum_nonneg'` or `sum_nonpos'` shows that rest has that sign too, so the absolute values can be removed.
   3. Suppose both |a| and |b| were greater than |sum|/2. Adding the two inequalities would force rest to have the wrong sign, which is a contradiction.
2. Under the hypothesis, every fermion has at least two constituents. So the multiset of its constituent charges has at least two elements.
3. By `charge_add`, this multiset sums to the observed charge `smCharge f.2`. Apply `charge_split` to it.
4. Use `Multiset.mem_map` to turn each element back into a basic field. This gives either a constituent b with |q_b| ≤ |Q|/2, or two constituents b and c with q_b < 0 < q_c.

## Why the hypothesis is needed
In the Standard-Model-like `elementaryWorld`, the electron is a single basic field with charge -1:
- Its only constituent has |q| = 1, which is more than 1/2, so (a) fails.
- It has no positively charged constituent, so (b) fails.

So `Result` is false there. The argument uses the wild part of the hypothesis (every particle has at least two constituents) together with charge additivity. Without the hypothesis, an electron can be one indivisible unit of charge.

```lean
/-- Every quark and lepton (charge Q) contains a constituent with |charge| ≤ |Q|/2,
or contains two constituents of opposite charge sign. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion,
    (∃ b ∈ w.content f, |w.basicCharge b| ≤ |smCharge f.2| / 2) ∨
    (∃ b ∈ w.content f, ∃ c ∈ w.content f, w.basicCharge b < 0 ∧ 0 < w.basicCharge c)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English "Result" section says the same thing as `Result`. The bounds it gives for each particle are right: electron |q| ≤ 1/2, neutrino q = 0, up |q| ≤ 1/3, down |q| ≤ 1/6. The only overreach is the title's "fractional sub-charge". For the neutrino, Result only requires zero charge or charges of both signs, which is not a fractional charge. And for any particle, (a) can hold with an integer or zero charge. This is a wording slip, not a different claim, so I give MATCH a YES.

**From the wild part.** NO. Result rests on one fact: a list of at least two same-sign numbers with sum Q has a smallest member, and that member's size is at most |Q|/n ≤ |Q|/2. Otherwise the numbers have mixed signs. That is grade-school arithmetic, not physics.
- The hypothesis is used only to supply "the list has at least two elements". That is just what "composite" means.
- Charge additivity is a modelling assumption, not part of the wild claim.
- The real preon content, "fewer basic species than quark and lepton species", is never used. Neither are generations, masses or sizes.
- So the theorem restates "made of ≥2 parts" plus additivity as "some part has at most half the total, or the parts partly cancel". The `elementaryWorld` counterexample only shows that a single-part object has no parts to split.
- Nothing here limits preon models beyond that trivial fact. Experiment says nothing on it either: it is not about the compositeness scale, the >7 TeV contact limits, or anomaly matching ('t Hooft).

**Novelty.** Preon models have always used constituents with fractional charge or with charges that cancel. In the Harari–Shupe rishon model, T has charge +1/3 and V is neutral, and the electron is built from three anti-T rishons (−1/3 each). Another model uses constituents of charge ±1/6. The general statement is the pigeonhole/averaging principle. Search used: "preon models constituent charges fractional rishon charge 1/3 composite lepton charge".
- https://en.wikipedia.org/wiki/Rishon_model
- https://arxiv.org/pdf/0803.0223 (Harari–Shupe model: T = +1/3, V = 0, hypercharges ±1/3)
- https://arxiv.org/pdf/1806.06015 (constituents with charges ±1/6)
- https://en.wikipedia.org/wiki/Preon

**Verdict.** Don't keep it. Lean checked it correctly, but the result is trivial, and the hypothesis is used only to say "at least two parts".
