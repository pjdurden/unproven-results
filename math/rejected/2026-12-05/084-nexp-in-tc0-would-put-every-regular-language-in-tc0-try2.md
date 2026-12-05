# NEXP in TC0 would put every regular language in TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [084-nexp-in-tc0-would-put-every-regular-language-in-tc0-try2.lean](084-nexp-in-tc0-would-put-every-regular-language-in-tc0-try2.lean)

## Result
Take any deterministic finite automaton over the binary alphabet, with states `Fin m`, transition function `δ`, start state `s` and accepting set `F`. Its language `{x | foldl δ s x ∈ F}` has non-uniform threshold circuits of polynomial size and constant depth. In other words, every regular language is in non-uniform TC0.

This is open without the hypothesis. The word problem of the group S5 is a regular language. By Barrington's theorem it is NC1-complete, so "all regular languages are in TC0/poly" is believed to be equivalent to NC1 ⊆ TC0/poly. Barrington's theorem is mentioned only as background. The proof does not use it.

## How it follows from the hypothesis
1. **The simulating machine.** Turn the automaton into a one-pass NTM `dfaNTM`. It has the automaton's states and no extra work symbols. In state `q` reading input bit `b`, it writes `b` back, moves right and enters `δ q b`. On a blank it has no moves, so it halts. Its accepting states are `F`.
2. **Configurations.** `cfg q L l` is the configuration in state `q` with left tape `L`. The head and the cells to its right hold the encoded list `l`, followed by blanks. On input `x`, the initial configuration is exactly `cfg s [] x`.
3. **One step, described exactly** (`step_iff`, `step_cfg_cons`, `not_step_nil`). A step reads an input bit `b`, leaves the cell unchanged, moves right and applies `δ`. From `cfg q L (b :: l)` the only successor is `cfg (δ q b) (L.cons b) l`. From `cfg q L []` there is no successor.
4. **Paths** (`reach_bound`). By induction on the input, every path from `cfg q L l` has length at most `|l|`. Any halting configuration on such a path is in state `foldl δ q l`.
5. **Accepting run** (`reach_run`). By induction, after exactly `|l|` steps the machine reaches `cfg (foldl δ q l) L' []`, and that configuration is halting.
6. **The language is in NEXP.** Every path has length at most `n ≤ 2^n ≤ 2^(n^1+1)`, so the time bound holds with `k = 1`. By steps 4 and 5, the machine accepts `x` exactly when `foldl δ s x ∈ F`.
7. **Apply the hypothesis.** The hypothesis turns step 6 into polynomial-size, constant-depth threshold circuits for the language.

## Why the hypothesis is needed
Without the hypothesis, nobody knows whether all regular languages have polynomial-size, constant-depth threshold circuits. Some regular languages are NC1-complete, for example the word problem of a non-solvable group such as S5. Putting them in TC0/poly would collapse NC1 into non-uniform TC0, which is a major open problem. The hypothesis is the only source of these circuits. The rest of the argument just checks that, in this exact model, a finite automaton is a special case of an exponential-time NTM.

```lean
/-- Every regular language (given by a DFA over `Bool` with states `Fin m`)
has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)),
    InTC0 {x : List Bool | x.foldl δ s ∈ F}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim says every DFA language over the binary alphabet has non-uniform circuits of polynomial size (`n^c + c`) and constant depth. That is exactly what `Result` states. The "believed to be equivalent to NC1 ⊆ TC0/poly" remark is labelled as background. It is actually a known equivalence, not just a belief: Barrington's theorem makes the S5 word problem NC1-complete under projections, and every regular language is in NC1. That wording is weak, but it doesn't change what the claim says.
- **From the wild part:** No. The result is a direct special case of the hypothesis. Regular languages lie in DTIME(n), so they are in NEXP. The proof only shows that a DFA is a one-pass NTM in this model, then applies the hypothesis to that one language. None of the "exponential search" power that makes the hypothesis wild is used. Any class inside NEXP would go through the same way, for example NC1, P, NP, PH or PSPACE. Choosing regular languages actually throws strength away: the standard consequence is NC1 ⊆ P ⊆ NEXP ⊆ TC0/poly, which is stronger and equally trivial. This is instantiating the hypothesis, so the answer is NO.
- **Novelty:** Known as folklore. TC0 ⊆ NC1 ⊆ P ⊆ NEXP is textbook, so NEXP ⊆ TC0 immediately collapses NC1 into non-uniform TC0, and with it all regular languages. This is the reason the open question "NEXP ⊄ TC0?" is considered much weaker than "NC1 ⊄ TC0". My search found no paper stating this exact sentence, which is expected for a one-line containment argument. The surrounding literature treats NC1 vs TC0 and NEXP vs TC0 as nested questions: Chen–Tell, and Chen–Tell–Williams on the non-uniform NC1 ⊆ TC0 consequences. Searched for: "NEXP ⊆ TC0 implies NC1 ⊆ TC0 regular languages threshold circuits".
- **Verdict:** Not worth keeping. It is a correct, Lean-checked special case of the hypothesis, but the conclusion is weaker than the obvious corollary NC1 ⊆ TC0/poly.

Sources:
- [TC0 – Wikipedia](https://en.wikipedia.org/wiki/TC0)
- [Chen–Tell, ECCC TR18-199](https://eccc.weizmann.ac.il/report/2018/199/)
- [Chen–Tell–Williams (weak uniformity), MIT](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [Behle–Krebs–Reifferscheid, regular languages in TC0 with linear wires, ECCC TR09-085](https://eccc.weizmann.ac.il/report/2009/085)
