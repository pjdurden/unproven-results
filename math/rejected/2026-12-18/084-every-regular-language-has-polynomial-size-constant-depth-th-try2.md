# Every regular language has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [084-every-regular-language-has-polynomial-size-constant-depth-th-try2.lean](084-every-regular-language-has-polynomial-size-constant-depth-th-try2.lean)

## Result
Assume NEXP ⊆ TC0. Then every language over {0,1} that a finite deterministic automaton recognizes has non-uniform TC0 circuits. These circuits have constant depth and polynomial size, and use unbounded fan-in AND, OR, NOT and threshold gates.

This matters because some regular languages are NC1-complete under very weak reductions. One example is the binary-encoded word problem of the symmetric group S5 (Barrington's theorem). So the Result implies NC1 ⊆ TC0 non-uniformly. That would collapse the circuit hierarchy below NC1, and whether it holds is a well-known open problem.

## How it follows from the hypothesis
1. **Tape view.** The right view of a tape is its head cell placed in front of the right half. The input tape `mk₁ l` has right view `l`. Writing a symbol and then moving right makes the right view equal to the old right half. If a right view starts with `y :: l`, the head reads `y` and the right half is `l`.
2. **The machine.** Turn a DFA `M` with states `Fin m` into a single-tape NTM. It keeps the same states, start state and accepting set, and has no extra work symbols. In state `q` reading input bit `b`, it has exactly one move: go to `M.step q b`, rewrite `b`, and move right. On a blank it has no move.
3. **Paths are determined.** If the remaining input is `b :: l`, the only possible step is the DFA step. If the remaining input is empty, the machine halts.
4. **Soundness.** By induction on `t`: any `t`-step path that starts with remaining input `l` splits `l = u ++ v` with `|u| = t`. The state it reaches is `evalFrom q u` and the remaining input is `v`.
5. **Completeness.** By induction on `l`: starting with remaining input `l`, there is a path of exactly `|l|` steps. It ends in state `evalFrom q l` with a blank under the head, so the machine has halted.
6. **The language is in NEXP.** By step 4, every path has length at most `|x|`, which is less than `2^(|x|^1+1)`. By steps 3 to 5, an accepting halted path exists exactly when `M` accepts `x`. So the DFA's language satisfies `InNEXP` with `k = 1`.
7. **Conclusion.** Applying the hypothesis gives `InTC0`.

## Why the hypothesis is needed
Without the hypothesis, the Result says that every regular language is in non-uniform TC0. By Barrington's theorem, the binary-encoded word problem of S5 is a regular language that is complete for NC1 under projections. So the Result implies NC1 ⊆ TC0/poly. Whether that holds is a central open problem in circuit complexity, and no unconditional proof is known.

The NEXP machine for a DFA language is very simple. What turns it into constant-depth threshold circuits is the assumed collapse of all of NEXP into TC0.

```lean
/-- The language over bits recognized by a DFA with states `Fin m`. -/
def dfaLang {m : ℕ} (M : DFA Bool (Fin m)) : Set (List Bool) :=
  {x | M.evalFrom M.start x ∈ M.accept}

/-- Every regular language over bits is in non-uniform TC0. -/
def Result : Prop :=
  ∀ (m : ℕ) (M : DFA Bool (Fin m)), InTC0 (dfaLang M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim says exactly what `Result` says: for every DFA over Bool with states `Fin m`, its language is in `InTC0` (non-uniform, constant depth, size at most n^c + c, gates AND/OR/NOT/threshold). It claims nothing beyond that. The remarks about Barrington and NC1 ⊆ TC0 are context, not extra claims.

**From wild.** No. This is a special case of the hypothesis. The proof only checks that a DFA language is in `InNEXP`: a deterministic left-to-right scan, which is a linear-time NTM with k = 1. It then applies `Hypothesis` to that one language. All the real work is the modelling (steps 1–6), and the hypothesis is used once, as given, at a single point. The consequence is far weaker than what the hypothesis gives you. Regular ⊆ NC1 ⊆ L ⊆ P ⊆ NEXP, so "NEXP ⊆ TC0 ⇒ NC1 ⊆ TC0/poly" is a textbook corollary of containments. Nothing here depends on exponential time or nondeterminism, which is the wild part. The same argument would go through from "DTIME(n) ⊆ TC0", or just from "NC1 ⊆ TC0", which is equivalent to the Result itself given Barrington. The Result is close to a restatement of NC1 ⊆ TC0/poly, a known open problem. It is not a new consequence of NEXP ⊆ TC0. The stronger known consequences go the other way, e.g. NEXP ⊆ P/poly ⇒ NEXP = MA (Impagliazzo–Kabanets–Wigderson).

The definitions show no sign of trivialising the hypothesis. `trans` is a Set over a finite type, so the machine is finite data. The level-based depth and the size bound n^c + c also hold for n = 0. Even so, the result is not worth keeping.

**Novelty.** The facts are standard. Regular languages are in NC1, and some regular languages (W(S5), i.e. non-solvable monoids) are NC1-complete (Barrington 1989; Barrington–Compton–Straubing–Thérien 1992). So "all regular languages ⊆ TC0" ⇔ NC1 ⊆ TC0 non-uniformly (via projections), which is open. Conditional results of the form NEXP ⊄ TC0/poly from faster SAT algorithms also appear in Williams' work. The implication from the hypothesis is immediate from the containment chain, so this is known.

Searches: "regular languages NC1-complete Barrington TC0 NC1 open problem NEXP not in TC0" (standard). Sources:
- [Regular languages in NC1 (Barrington et al., Deep Blue)](https://deepblue.lib.umich.edu/handle/2027.42/30017?show=full)
- [What Formal Languages Can Transformers Express? A Survey (arXiv 2311.00208)](https://arxiv.org/pdf/2311.00208): W(S5) is NC1-complete, so it is not in TC0 unless TC0 = NC1
- [Barrington guest lecture, UMass](https://people.cs.umass.edu/~immerman/cs601/BarringtonGuestLecture.pdf)
- [Williams, Weak Uniformity (journal rev.)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf): conditional NEXP ⊄ TC0/poly
- [ECCC TR11-095](https://eccc.weizmann.ac.il/report/2011/095/download)
- [Wikipedia: TC0](https://en.wikipedia.org/wiki/TC0)
