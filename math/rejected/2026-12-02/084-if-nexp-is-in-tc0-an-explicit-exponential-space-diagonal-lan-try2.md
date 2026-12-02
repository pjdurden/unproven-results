# If NEXP is in TC0, an explicit exponential-space diagonal language is not in NEXP

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-an-explicit-exponential-space-diagonal-lan-try2.lean](084-if-nexp-is-in-tc0-an-explicit-exponential-space-diagonal-lan-try2.lean)

## Result
Fix the threshold-circuit size bound B(n) = 2^((log₂ n)^2). When n is a power of 2 this equals n^(log₂ n). Encode each set A ⊆ {0,1}^n as a number t < 2^(2^n) in the standard way: read A as a truth table of length 2^n, then read that truth table as a base-2 numeral. Let HardSlice(n) be the set with the smallest such number that no threshold circuit of size at most B(n) computes, at any depth. Let HardLang be the language whose length-n strings are exactly HardSlice(n).

**Result:** HardLang is not in NEXP.

HardLang can be decided in exponential space by brute force: go through the truth tables in order and test each one against every circuit of size at most B(n). So the Result gives a concrete separation of NEXP from EXPSPACE. Whether NEXP ≠ EXPSPACE holds without any assumption is an open question.

## How it follows from the hypothesis
1. **Gate codes.** Each gate maps to a code in a finite set. The code is a 2-bit tag, a capped threshold min(k, |S|+1), and the wire set S. Two gates with the same code hold on exactly the same wire valuations (`gateCode_holds`). Capping is safe because a gate whose threshold is above |S| never fires.
2. **Acceptance depends only on codes.** `accSet` is the set of inputs a gate table accepts. It depends on the gates only through when they hold (`accSet_congr`). So `codeSet`, which reads a code table back as a set, returns the set the circuit accepts (`codeSet_spec`).
3. **Counting.** The type `CircCode n s` holds all code tables of size at most s. It has at most 2^((2(n+s)+4)s+2s) elements (`card_fiber_le`, `card_codes_le`). If every set A ⊆ {0,1}^n had a circuit of size at most s, then `codeSet` would map onto all 2^(2^n) sets. That is impossible when (2(n+s)+4)s+2s < 2^n, so some set has no such circuit (`exists_hard`).
4. **Arithmetic.** Take n = 2^(c+8). Then B(n) = 2^((c+8)^2) (`hardBound_pow`), and two facts hold:
   - the counting condition from step 3 is satisfied, using 2(c+8)^2+4 < 2^(c+8) (`quad_lt`, `count_ok`);
   - the TC0 size bound fits under B(n): n^c + c ≤ B(n) (`poly_le`).
5. **The least hard truth table.** Whenever some set is hard, HardSlice(n) is the hard set with the smallest index, so it has no circuit of size at most B(n) (`hardSlice_not_small`).
6. **Reading lengths.** For x of length n, List.ofFn x is in HardLang exactly when x is in HardSlice(n) (`mem_hardLang`).
7. **Main step.** Suppose HardLang were in NEXP. The hypothesis then gives depth-d threshold circuits of size at most n^c + c for it. At n = 2^(c+8), step 4 shows this size is at most B(n), so a small circuit would compute HardSlice(n). That contradicts step 5.

## Why the hypothesis is needed
HardLang can be decided in exponential space. Proving it is outside NEXP with no assumption would separate NEXP from EXPSPACE, which is open. The counting in steps 1 to 5 holds without the hypothesis, but it only shows that HardLang has no small circuits. The hypothesis is what takes "no small circuits" to "not in NEXP", because it turns membership in NEXP into polynomial-size threshold circuits.

```lean
/-- `A` is computed by a threshold circuit (any depth) with at most `s` gates. -/
def SmallThr (n s : ℕ) (A : Set (Fin n → Bool)) : Prop :=
  ∃ C : ThrCircuit n, C.size ≤ s ∧ ∀ x : Fin n → Bool, C.Accepts x ↔ x ∈ A

/-- Quasi-polynomial size bound `2^((log n)^2)`. -/
def hardBound (n : ℕ) : ℕ := 2 ^ (Nat.log 2 n ^ 2)

/-- Sets as predicates. -/
def setPropEquiv (α : Type) : Set α ≃ (α → Prop) where
  toFun := fun A x => x ∈ A
  invFun := fun p => {x | p x}
  left_inv := by intro A; ext x; simp
  right_inv := by intro p; funext x; simp

/-- Standard binary encoding of truth tables on `n` bits. -/
def ttEquiv (n : ℕ) : Set (Fin n → Bool) ≃ Fin (2 ^ (2 ^ n)) :=
  (setPropEquiv (Fin n → Bool)).trans
    ((Equiv.arrowCongr
      ((Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv)
      (Equiv.propEquivBool.trans finTwoEquiv.symm)).trans finFunctionFinEquiv)

/-- The first truth table (in the binary enumeration) with no threshold circuit
of size at most `hardBound n`. -/
def HardSlice (n : ℕ) : Set (Fin n → Bool) :=
  {x | ∃ t : Fin (2 ^ (2 ^ n)),
    ¬ SmallThr n (hardBound n) ((ttEquiv n).symm t) ∧
    (∀ t' : Fin (2 ^ (2 ^ n)), t' < t → SmallThr n (hardBound n) ((ttEquiv n).symm t')) ∧
    x ∈ (ttEquiv n).symm t}

/-- The diagonal language: its length-`n` slice is `HardSlice n`. -/
def HardLang : Set (List Bool) :=
  {w | ∃ (n : ℕ) (x : Fin n → Bool), List.ofFn x = w ∧ x ∈ HardSlice n}

def Result : Prop := ¬ InNEXP HardLang
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The central claim, "HardLang is not in NEXP" under the hypothesis, does match `Result`. But the English says more than the Lean does:
  - It says HardLang can be decided in exponential space, and that the Result is therefore "a concrete separation of NEXP from EXPSPACE." Nothing in the Lean shows HardLang is in EXPSPACE. The claim is believable, but it is not checked, and the separation framing depends on it.
  - It writes B(n) = 2^((log₂ n)^2), but `hardBound` uses `Nat.log 2 n`, which is the floor of log₂ n. For n that is not a power of 2, the bound is smaller than the English says.
  - Because I'm unsure and the extra claim is unchecked, I answer NO.
- **FROM_WILD.** This is the hypothesis turned around and applied to one language, glued to a standard counting argument:
  - Without any assumption, Shannon/Kannan-style counting shows that HardLang has no threshold circuits of quasi-polynomial size.
  - The hypothesis says every NEXP language has polynomial-size TC0 circuits. Turned around, that becomes: a language with no small circuits is not in NEXP.
  - The only part of the hypothesis used is "NEXP has polynomial-size circuits." The constant depth, the threshold gates and the TC0 structure play no role. Plain NEXP ⊆ P/poly would give the same result.
  - Nothing new comes from the wild part. It is an instantiation, with the real work being counting arguments that are already known.
- **NOVELTY.** This consequence is textbook-level and weaker than what is already known:
  - Counting shows EXPSPACE contains languages that need circuits of size about 2^n/n. That is Kannan-style diagonalisation, standard in Arora–Barak. I didn't find a dedicated source in my search, so this rests on the textbook argument.
  - Impagliazzo–Kabanets–Wigderson: if NEXP ⊆ P/poly, then NEXP = MA. MA is inside PSPACE, so NEXP = PSPACE, and the space hierarchy theorem then gives NEXP ≠ EXPSPACE.
  - So under the hypothesis, NEXP ≠ EXPSPACE is already a known and stronger consequence. The Lean result only names one explicit witness language for it.
- **Verdict.** Not worth keeping: it is a decorative use of the hypothesis on top of known counting arguments, and the conclusion is already implied by IKW.
- **Search.** One query: "NEXP ⊆ P/poly implies NEXP = MA Impagliazzo Kabanets Wigderson; EXPSPACE not in P/poly counting."

Sources:
- [IKW, In search of an easy witness (Kabanets page)](https://www.cs.sfu.ca/~kabanets/Research/ikw.html)
- [Ta-Shma lecture notes on Karp–Lipton / IKW](https://cs.tau.ac.il/~amnon/Classes/2019-Derandomization/Lectures/2018-BPP/KarpLiptonThms.pdf)
- [Cornell notes: easy witness](https://courses.cs.cornell.edu/cs6815/2018fa/easy_witness.pdf)
- [Kabanets survey, Hardness as randomness](https://arxiv.org/pdf/cs/0304040)
