# NEXP in TC0 implies that the bitwise upward closure of every NEXP language is in non-uniform TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [084-nexp-in-tc0-implies-that-the-bitwise-upward-closure-of-every-try2.lean](084-nexp-in-tc0-implies-that-the-bitwise-upward-closure-of-every-try2.lean)

## Result
Let L be a language of bit strings. Define Up(L) as the set of strings x for which some z in L has the same length as x and every 1 of z is also a 1 of x. Up(L) is the smallest monotone language that contains L, built separately at each input length.

Result: for every L in NEXP, Up(L) has polynomial-size, constant-depth threshold circuits.

Up(L) can be much harder than L, even when L is easy to check. For example, let L be the set of graph encodings whose edge set is exactly one k-clique. Then Up(L) is k-CLIQUE. So the Result puts into TC0 every monotone language of the form "contains a witness pattern from an NEXP set". This includes monotone NP-complete problems.

## How it follows from the hypothesis
1. **The simulating machine.** From an NTM M we build a machine `upM M`. It has two copies of M's states, a main copy and a back copy. Its alphabet has two extra symbols, so every M symbol m gets an injective encoding `enc m` that is never a raw input bit.
2. **Lazy guessing.** In a main state, `upM M` reads the head cell:
   - If the cell holds an encoded symbol, it takes one of M's transitions and writes encoded symbols.
   - If the cell still holds a raw input bit b', it resolves the cell first. It writes `enc r` for a nondeterministically chosen r with r ≤ b', moves right, and enters the back copy.
   - The back copy writes back the symbol it reads and moves left (`back_eq`).

   So each 1 of x can be read as 0 or as 1, and the choice is fixed the first time the cell is visited.
3. **Cell relation.** `RS a' m` holds when the simulating cell a' is either `enc m`, or a raw bit b' while m is a bit b with b ≤ b'. `RC` extends this to whole configurations, cell by cell, through `Tape.nth`. Matching write-and-move steps preserve the relation (`RS_step`). One step can also be undone on the M side: `pre_head` and `pre_rel` recover the earlier M tape using `pre_eq`.
4. **Forward simulation** (`normalize`, `fwd_sim`). An accepting, halting run of M from c lifts to an accepting, halting run of `upM M` from any configuration related to c. If the head cell is still raw, two steps first resolve it to M's bit, and then M's step is copied.
5. **Backward simulation** (`back_sim`). This is a strong induction on the length t of a run of `upM M` that starts in a main state. It produces a related M configuration and an M run of length s with t ≤ 3s + 2, and t ≤ 3s when the head is not a raw bit. If the run ends in a main state, its final configuration is related to the end of the M run.
6. **Initial configurations** (`init_rel_fwd`, `init_rel_back`). The start configuration of `upM M` on x is related to M's start configuration on z exactly when z has the same length as x and is bitwise below x.
7. **Halting and acceptance transfer** (`halt_back`). A halted main configuration of `upM M` cannot have a raw bit under the head, because a resolve step would still be available. So the related M configuration is also halted, and the accepting states correspond.
8. **Up(L) is in NEXP** (`up_NEXP`). By steps 5 and 6, every path of `upM M` has length at most 3·2^(n^k+k) + 2, which is at most 2^(n^(k+3)+k+3) (`bound_arith`). Steps 4 to 7 show that `upM M` accepts x exactly when x ∈ Up(L).
9. **Conclusion.** Apply the hypothesis to Up(L).

## Why the hypothesis is needed
Up(L) is usually much harder than L. Deciding it directly means taking an OR over up to 2^n candidate witnesses z ≤ x. Monotone languages such as k-CLIQUE with k around n^(1/2) arise as Up(L) for some L in P. Whether such languages have polynomial-size TC0 circuits is open, so the Result cannot be proved outright with current knowledge. The closure argument in step 8 only puts Up(L) in NEXP. Getting circuits from that takes the hypothesis.

```lean
/-- The upward closure of a language under the bitwise order: `x` is in it when
some `z ∈ L` of the same length has every `1` of `z` also set in `x`. -/
def UpClosure (L : Set (List Bool)) : Set (List Bool) :=
  {x | ∃ z ∈ L, z.length = x.length ∧
    ∀ i : ℕ, z.getD i false = true → x.getD i false = true}

/-- Upward closures of NEXP languages have polynomial-size constant-depth
threshold circuits. -/
def Result : Prop :=
  ∀ L : Set (List Bool), InNEXP L → InTC0 (UpClosure L)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement says the same thing as `Result`: for every NEXP language L, Up(L) is in non-uniform TC0, with Up taken bitwise and separately at each input length. Calling Up(L) "the smallest monotone language containing L at each length" is accurate, and so is the k-CLIQUE example. The English does not claim more than the Lean.
- **FROM_WILD:** The hypothesis is only used once, in a direct way. The whole argument (steps 1–8) proves one thing: NEXP is closed under bitwise upward closure. That fact is easy and standard. A machine for Up(L) guesses some z ≤ x of the same length and runs M on z, which adds only polynomial overhead. The final step then applies "NEXP ⊆ TC0" to the NEXP language Up(L). So `Result` is the hypothesis restricted to one subfamily of NEXP languages, namely the upward-closed ones. Nothing new about TC0 or about threshold circuits comes out of it. The careful Lean simulation (lazy guessing, back copy, `bound_arith`) is formal bookkeeping for a closure property any textbook would accept in one line. The "Why the hypothesis is needed" section is right that Up(L) can be hard. But that only shows `Result` isn't known unconditionally. It doesn't make `Result` more than a direct instance of the hypothesis. Under the rules ("special case / instantiated use → NO"), this is a NO.
- **NOVELTY:** I searched for "NEXP contained in TC0 consequences monotone closure upward closure NEXP languages" and found no paper stating this exact corollary. The search did confirm that NEXP ⊄ TC0 is still open (Santhanam–Williams, Williams' ACC paper). I'm marking it KNOWN anyway, because the logic is folklore: "C ⊆ D and the languages are in C, so they are in D", with C closed under existentially guessing a witness below x. Nobody would publish it as a separate result.
- **Verdict:** Not worth keeping. It is a correctly formalised restatement of the hypothesis for one subclass of NEXP languages.

Sources:
- [Santhanam–Williams, Natural Proofs (journal)](https://people.csail.mit.edu/rrw/natural-journal.pdf)
- [Williams, Weak Uniformity (journal rev)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [Williams, ACC lower bound for NEXP](https://khoury.northeastern.edu/~viola/classes/papers/accnexp.pdf)
- [ECCC 2018/199](https://eccc.weizmann.ac.il/report/2018/199/download)
- [Quantified Derandomization of Linear Threshold Circuits](https://arxiv.org/pdf/1709.07635)
