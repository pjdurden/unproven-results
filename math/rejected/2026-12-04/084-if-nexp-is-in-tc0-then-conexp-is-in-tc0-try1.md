# If NEXP is in TC0, then coNEXP is in TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-then-conexp-is-in-tc0-try1.lean](084-if-nexp-is-in-tc0-then-conexp-is-in-tc0-try1.lean)

## Result
Every language whose complement is decided by a nondeterministic Turing machine in exponential time has non-uniform threshold circuits of polynomial size and constant depth. In other words, coNEXP is contained in non-uniform TC0. In Lean: for every `L` with `InNEXP L`, the complement `Lᶜ` satisfies `InTC0`.

## How it follows from the hypothesis
1. Apply the hypothesis to `L`. This gives a depth bound `d`, a size exponent `c`, and for each `n` a circuit `C` with at most `n^c + c` gates and all levels below `d` that decides `L` on inputs of length `n`.
2. Gates can be moved along an embedding of wire types (`Gate.emb`). Moving a gate this way maps its wire set by the embedding (`Gate.wires_emb`), and its truth value becomes the old gate read through the composed valuation (`Gate.holds_emb`).
3. Build `negCirc C`. It copies every gate of `C` through the embedding `Fin size → Fin (size+1)`, then adds one new last gate that negates the old output. The new gate gets level `level(out) + 1`, so levels still strictly increase along wires (`negLevel_lt`). Every level is below `d + 1` (`negLevel_bound`), and the size is `size + 1 ≤ n^(c+2) + (c+2)` (`powBound`).
4. A gate's truth value depends only on the values of its own wires (`Gate.holds_congr`).
5. Uniqueness (`consistent_unique`): two consistent valuations of a leveled circuit agree on every gate. The proof is by induction on the level.
6. Existence (`exists_consistent`): repeat the one-step update `stepV`. By induction on `t`, the gates below level `t` stop changing after `t` rounds (`iter_stable`). So after `d` rounds the valuation is consistent.
7. Valuations of `negCirc C` match valuations of `C` with one extra bit equal to the negated output (`negCirc_holds_castSucc`, `negCirc_holds_last`, `negCirc_consistent`). Together with steps 5 and 6 this gives: `negCirc C` accepts `x` if and only if `C` rejects `x` (`negCirc_accepts`).
8. Combining steps 1, 3 and 7 shows that `Lᶜ` is in TC0 with depth `d+1` and size exponent `c+2`.

## Why the hypothesis is needed
Whether coNEXP has polynomial-size constant-depth threshold circuits is an open problem. No known lower bound rules it out, and no known construction gives it. It would even imply that coNEXP has polynomial-size circuits, which is also open. The only source of circuits for exponential-time complements here is the hypothesis, applied to the NEXP language `L`. The rest of the argument is a closure property of non-uniform TC0, and it needs the existence and uniqueness of circuit evaluation to be proved from scratch.

```lean
/-- coNEXP is contained in non-uniform TC0: complements of NEXP languages have
polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP L → InTC0 Lᶜ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **1. MATCH.** Result says that for every L with InNEXP L, Lᶜ is in InTC0. That is exactly "coNEXP ⊆ non-uniform TC0," which is what the English claims. The English adds nothing beyond that.

**2. FROM_WILD.** The Result does need the hypothesis, since coNEXP ⊆ TC0/poly is open on its own. But the hypothesis is used in a trivial way. Non-uniform TC0 is closed under complement: you add one NOT gate on top of the output, which raises the depth by 1 and the size by 1. So "NEXP ⊆ TC0/poly ⇒ coNEXP ⊆ TC0/poly" is just this closure property applied to the hypothesis. The two statements are equivalent, and the Result is a restatement of the hypothesis. The long proof (existence and uniqueness of a consistent valuation, level induction) only checks that the Lean circuit model evaluates the way it should. It adds nothing mathematically. Not worth keeping.

**3. NOVELTY.** I searched for "TC0 closed under complement NEXP coNEXP non-uniform TC0 circuits". No paper states this implication explicitly, because it is folklore: closure of circuit classes under complement by negating the output is textbook material. The search did confirm that NEXP ⊄ TC0/poly is open, which matches the "Why the hypothesis is needed" section. But that is exactly why the implication adds nothing: it is the hypothesis itself with the output negated.

Sources:
- [Wikipedia: TC0](https://www.wikipedia.org/wiki/TC0)
- [Williams, Weak Uniformity (journal rev.)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [ECCC TR12-007](https://eccc.weizmann.ac.il/report/2012/007/download)
- [Chen–Kabanets, COCOON](https://www2.cs.sfu.ca/~kabanets/papers/CK-cocoon.pdf)
- [Williams, ACC lower bounds for NEXP](https://khoury.northeastern.edu/~viola/classes/papers/accnexp.pdf)
