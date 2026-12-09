# If NEXP is in TC0, every regular language is in non-uniform TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-every-regular-language-is-in-non-uniform-t-try2.lean](084-if-nexp-is-in-tc0-every-regular-language-is-in-non-uniform-t-try2.lean)

## Result

Every language over {0,1} that a deterministic finite automaton accepts has polynomial-size, constant-depth threshold circuits. This is the non-uniform TC0 family of the frozen statement: for each automaton there are constants d and c, and for every input length n there is a circuit with at most n^c + c gates, all on levels below d.

This matters because of a known theorem that the Lean proof does not use. By Barrington's theorem, some regular languages are NC1-complete, for example the word problem of the group S5. So "every regular language is in TC0" is equivalent to NC1 ⊆ TC0 (non-uniformly), which is a well-known open collapse. The hypothesis gives it as a consequence.

## How it follows from the hypothesis

1. Fix an automaton `M` with states `Fin m`. Build a single-tape machine `dfaNTM M` with the same states, start state and accepting set, and no extra work symbols. When it reads input bit `b` in state `q`, its only move is to state `M.step q b`, rewrite `b`, and move right. When it reads a blank it has no moves, so it halts.
2. `step_cons`: on a tape whose right part is `b :: l`, the only successor configuration is `(M.step q b, tape shifted past b)`. `step_nil`: once the input is used up the head sees a blank and no step is possible.
3. `dfa_reach` (by induction on the unread input `l`): every run from `(q, tape with l unread)` has at most `|l|` steps. If it ends in a halted configuration, that configuration's state is `M.evalFrom q l`.
4. `dfa_run` (by induction): there is a run of exactly `|l|` steps that ends in a halted configuration whose state is `M.evalFrom q l`.
5. `dfa_nexp`: the initial configuration is the case `q = start` with an empty left tape. By step 3, every run takes at most `n` steps, and `n < 2^(n+1) = 2^(n^1+1)` (lemma `my_lt_two_pow`). By steps 3 and 4, the machine accepts exactly when `M.evalFrom M.start x ∈ M.accept`, which is `x ∈ M.accepts`. So `M.accepts` is in NEXP with k = 1.
6. `main`: apply the hypothesis to `M.accepts`.

## Why the hypothesis is needed

Without it, the result says that all regular languages are in TC0. Together with Barrington's theorem, that is equivalent to NC1 ⊆ TC0 non-uniformly, and this is open. Nobody knows unconditionally that the S5 word problem has polynomial-size, constant-depth threshold circuits. Here that property comes only from the hypothesis's collapse of all of NEXP into TC0. The automaton simulation supplies a NEXP machine for the language, and the hypothesis turns it into a circuit family.

```lean
/-- Every regular language (accepted by a finite automaton on bits) has
polynomial-size, constant-depth threshold circuits. -/
def Result : Prop := ∀ (m : ℕ) (M : DFA Bool (Fin m)), InTC0 M.accepts
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says that if NEXP ⊆ TC0, then every DFA-recognizable language over bits is in non-uniform TC0, with size n^c + c and depth below d. That is exactly what `Result` says. The extra remarks are background and are correct: Barrington's theorem makes the S5 word problem NC1-complete, so the statement "all regular languages are in TC0" is equivalent to NC1 ⊆ TC0 non-uniformly, which is open. Those remarks don't enlarge what is formally claimed.
- **From the wild part: no.** The result is a special case of the hypothesis. Regular languages are in DTIME(n), which is inside P, which is inside NEXP. The Lean proof only builds a linear-time machine that simulates the DFA, shows the language is in `InNEXP` with k = 1, and then applies the hypothesis to it. Nothing about the exponential-time, nondeterministic part of NEXP is used. The hypothesis is simply applied to a language that is known to be in REG ⊆ NC1, and the conclusion is the hypothesis cut down to that class. Any weaker collapse would give the same result, for example NC1 ⊆ TC0, L ⊆ TC0, or P ⊆ TC0. The only real content is the DFA-to-NTM encoding in Lean, which is modelling work, not mathematics. The fact that the conclusion is itself open doesn't help: the conclusion "regular ⊆ TC0" is open only because it is equivalent to NC1 ⊆ TC0, and the hypothesis contains NC1 ⊆ TC0 directly, because NC1 ⊆ NEXP.
- **Novelty: known.** It follows trivially from REG ⊆ NC1 ⊆ P ⊆ NEXP. Barrington's NC1-completeness of S5 is textbook material, and the problem of whether NC1 ⊆ TC0 is a standard open problem. My search confirmed the Barrington and NC1 side. It turned up nothing that discusses NEXP ⊆ TC0 itself, but no source is needed for an inclusion this direct.
- **Verdict:** Not worth keeping. This is a special case of the hypothesis presented as a consequence.

Sources:
- [What Formal Languages Can Transformers Express? A Survey (arXiv 2311.00208)](https://arxiv.org/pdf/2311.00208)
- [Rethinking Transformers in Solving POMDPs (arXiv 2405.17358)](https://arxiv.org/pdf/2405.17358)
- [Regular languages in NC1 (Barrington–Compton–Straubing–Thérien)](https://deepblue.lib.umich.edu/items/82554b91-d105-45dd-ab03-dca505ddc474)
- [ECCC 2011/095](https://eccc.weizmann.ac.il/report/2011/095/download)
- [Barrington guest lecture, UMass](https://people.cs.umass.edu/~immerman/cs601/BarringtonGuestLecture.pdf)
