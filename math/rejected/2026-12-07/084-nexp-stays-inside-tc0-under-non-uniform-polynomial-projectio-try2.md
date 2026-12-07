# NEXP stays inside TC0 under non-uniform polynomial projections, so polynomial advice is absorbed

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [084-nexp-stays-inside-tc0-under-non-uniform-polynomial-projectio-try2.lean](084-nexp-stays-inside-tc0-under-non-uniform-polynomial-projectio-try2.lean)

## Result
Let M be a nondeterministic Turing machine whose computation paths on inputs of length n all have length at most 2^(n^k+k). Let a non-uniform projection family have length at most n^k+k. The family maps each input x of length n to a word of length len(n). Each letter of that word is a constant bit, an input bit x_i, or a negated input bit. Which letter goes where may depend on n in any way, even an uncomputable one. Then the set of inputs x for which M accepts the projected word has polynomial-size, constant-depth threshold circuits.

The constant letters can hardwire any advice string of polynomial length. So the result covers NEXP with polynomial advice. It also covers every language that reduces to an NEXP language by non-uniform projections, and some of those languages are undecidable. The converse is proved as `reverse`: the identity projection gives back the hypothesis. So the result is equivalent to the hypothesis but covers a much larger class.

## How it follows from the hypothesis
1. The language L' of words that M accepts is in NEXP, with the same machine and the same k. By the hypothesis, L' is in TC0 with some depth d and size bound m^c + c.
2. Fix n and set m = len(n). Take the circuit C for L' on m inputs. For each of the m positions, add one copy gate at level 0. A copy gate is one of:
   - a constant, built as an empty AND or an empty OR,
   - an AND over the single input wire x_i,
   - a NOT of x_i.
   
   Then move every gate of C up one level and rewire input j of C to copy gate j (`compose`). Each position gets its own copy gate, so the wire map is injective and threshold counts stay the same (`Gate.mapE`, `holds_mapE`, `holds_mapE'`).
3. The new circuit accepts x exactly when C accepts the projected word (`compose_accepts`). Each direction moves a gate valuation across the construction, so uniqueness of valuations is never needed.
4. The circuit is built over the gate type `Fin m ⊕ Fin C.size`. It is moved to `Fin` gates through `Fintype.equivFin`, and levels and acceptance are kept (`GCirc.toThr`, `toThr_accepts`).
5. The depth becomes d+1. The size is at most m + m^c + c, with m ≤ n^k + k. Elementary arithmetic bounds this by n^c' + c', where c' depends only on k and c (`absorb`, `size_bound`).
6. The projected word built from `List.ofFn x` is the same list as the one built with `List.range` and `List.map` (`ofFn_eq_range_map`, `getD_ofFn`). This shows the circuit decides the stated language.
7. Converse: take len(n) = n and the literals x_j, and weaken the time bound from k to k+1 (`exp_mono`, `le_n`). The projected word is then x itself (`map_getD_range`), which gives NEXP ⊆ TC0.

## Why the hypothesis is needed
The identity projection alone already gives every NEXP language polynomial-size, constant-depth threshold circuits. `reverse` proves that the Result implies the Hypothesis. So a proof of the Result without the hypothesis would settle whether NEXP ⊆ TC0, which is open.

```lean
/-- A literal: a constant bit, the `i`-th input bit, or its negation
(an out-of-range bit reads as `false`). -/
inductive Lit : Type
  | const (b : Bool) : Lit
  | pos (i : ℕ) : Lit
  | negl (i : ℕ) : Lit

/-- Value of a literal on an input word. -/
def Lit.eval (x : List Bool) : Lit → Bool
  | .const b => b
  | .pos i => x.getD i false
  | .negl i => !(x.getD i false)

/-- Every language obtained from an exponential-time NTM by a non-uniform,
polynomial-length projection (letters are constants, input bits or negated input bits)
is in non-uniform TC0. This contains NEXP with polynomial advice. -/
def Result : Prop :=
  ∀ (M : NTM) (k : ℕ) (len : ℕ → ℕ) (red : ℕ → ℕ → Lit),
    (∀ (x : List Bool) (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c →
        t ≤ 2 ^ (x.length ^ k + k)) →
    (∀ n : ℕ, len n ≤ n ^ k + k) →
    InTC0 {x : List Bool |
      M.Accepts ((List.range (len x.length)).map (fun j => (red x.length j).eval x))}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English describes the Lean Result accurately. The machine has an exponential time bound with constant k. The projection has length at most n^k+k and is non-uniform, with each letter a constant, an input bit or a negated input bit. The conclusion is non-uniform TC0 with constant depth and size n^c+c. Two parts of the English are commentary, not part of the Result: "covers NEXP/poly" and "some languages are undecidable". Both are correct consequences, because the constant letters can hardwire x followed by an advice string. The converse `reverse` is a separate lemma, and the English labels it that way. Nothing claimed goes beyond what the Result states.
- **From the wild part:** No. Non-uniform TC0 is closed under non-uniform projections. You add one layer of copy, constant or negation gates, so depth grows by 1 and size by m. That fact is standard and needs nothing from the hypothesis. The Result is just "Hypothesis + TC0 is closed under projections". By the proof's own `reverse`, it is equivalent to the Hypothesis. So the hypothesis is used once, applied to the single language L' accepted by the machine, and then closed off with a routine composition step. This is a restatement of the hypothesis, not a consequence that depends on what makes it wild. The phrase "covers a much larger class" is misleading. NEXP/poly ⊆ TC0 (that is, TC0/poly) is the same statement as NEXP ⊆ TC0, because the "TC0" in the Lean is already non-uniform, so it absorbs the advice for free.
- **Novelty:** This is folklore. Closure of non-uniform circuit classes under projections, and the fact that advice is absorbed by C/poly, are textbook material. Circuit-lower-bound papers routinely use "C closed under projections" as a standing assumption: Williams-style NEXP lower bounds, and Chen–Williams on how advice relates to uniformity for TC0. I found no source that states this exact formulation, but it is standard.
- **Searches:** "non-uniform TC0 closed under projections NEXP ⊆ TC0 equivalent NEXP/poly advice". Sources:
  - [arxiv 2001.07788](https://www.arxiv.org/pdf/2001.07788)
  - [core.ac.uk 225000525](https://core.ac.uk/download/225000525.pdf)
  - [ECCC 2012/059](https://eccc.weizmann.ac.il/report/2012/059/download)
  - [Williams, Weak Uniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
  - [Chen STOC 2019 TC0 slides](https://chen-lijie.github.io/STOC_2019_TC0_slides.pdf)
  - [Wikipedia TC0](https://en.wikipedia.org/wiki/TC0)
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis plus a trivial closure property.
