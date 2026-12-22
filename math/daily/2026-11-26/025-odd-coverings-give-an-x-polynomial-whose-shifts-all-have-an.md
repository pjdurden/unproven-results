# Odd coverings give an 𝔽₂[X] polynomial whose shifts all have an odd cyclotomic factor

- Hypothesis: #25 An odd covering system exists ([file](../../hypotheses/025-an-odd-covering-system-exists.md), [Lean](../../formal/H025.lean))
- Date: 2026-11-26
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [025-odd-coverings-give-an-x-polynomial-whose-shifts-all-have-an.lean](025-odd-coverings-give-an-x-polynomial-whose-shifts-all-have-an.lean)
- Paper (preprint): [025-odd-coverings-give-an-x-polynomial-whose-shifts-all-have-an.pdf](025-odd-coverings-give-an-x-polynomial-whose-shifts-all-have-an.pdf) ([LaTeX source](025-odd-coverings-give-an-x-polynomial-whose-shifts-all-have-an.tex)), DOI [10.5281/zenodo.25513810](https://doi.org/10.5281/zenodo.25513810)

## Result
There is a polynomial k with coefficients in the field 𝔽₂ = ZMod 2 with this property: for every n ≥ 0, the polynomial k·Xⁿ + 1 is divisible in 𝔽₂[X] by a cyclotomic polynomial Φ_m, where m is odd and m > 1.

This is a characteristic-2 version of the Sierpiński phenomenon. Over 𝔽₂ every nonzero element of the algebraic closure is a root of unity of odd order. For odd m, Φ_{2m} = Φ_m in 𝔽₂[X], and the factors coming from powers of 2 are powers of X + 1. So "odd m > 1" only removes the factor X + 1. The result asks for one fixed k such that every shift k·Xⁿ + 1 contains a full cyclotomic polynomial as a factor, not just one irreducible factor of it.

## How it follows from the hypothesis
1. Take an odd covering: a finite set S of distinct odd moduli, each greater than 1, with residues a_m, such that every integer is in some class a_m mod m.
2. Distinct odd moduli give coprime factors. For distinct odd m and m′, the product Φ_m·Φ_{m′} divides X^{mm′} − 1, because it is part of the product of Φ_d over the divisors d of mm′. Since mm′ is odd, X^{mm′} − 1 is separable over 𝔽₂. A divisor of a separable polynomial is separable, and a separable product has coprime factors. So Φ_m and Φ_{m′} are coprime in 𝔽₂[X] (lemma `cyc_coprime`).
3. Chinese remaindering. For each m in S, Φ_m is coprime to Q_m, the product of Φ_j over the other moduli j. So there are u_m and v_m with u_m·Q_m + v_m·Φ_m = 1. Let e_m = (−a_m) mod m and set k = Σ_m X^{e_m}·u_m·Q_m. Every term with j ≠ m contains Φ_m, so Φ_m divides k − X^{e_m}.
4. Given n, the covering gives some m in S with n ≡ a_m (mod m). Then m divides e_m + n, so Φ_m divides X^m − 1, which divides X^{e_m+n} − 1.
5. Since 2 = 0 in 𝔽₂[X], we have k·Xⁿ + 1 = (k − X^{e_m})·Xⁿ + (X^{e_m+n} − 1). Both terms are divisible by Φ_m, so Φ_m divides k·Xⁿ + 1.

## Why the hypothesis is needed
Suppose Φ_m divides k·Xⁿ + 1. Then k(ζ)·ζⁿ = 1 at every primitive m-th root of unity ζ. That holds exactly when n is in one fixed class mod m. So each odd m covers at most one residue class of exponents. Because all primitive m-th roots are required, several Frobenius orbits cannot be used to place several classes on the same modulus.

If only finitely many m were ever needed, these classes would form a covering of ℕ with distinct odd moduli greater than 1. By periodicity that is an odd covering of ℤ, which is the open hypothesis itself. An unconditional proof would therefore need one fixed k whose shifts pick up full cyclotomic factors of unboundedly large odd order, and no such construction is known. Without the covering, natural candidates fail quickly. For example, with k = X² + X and n = 1, the shift is X³ + X² + 1. It is irreducible and contains only half of Φ₇.

```lean
/-- A polynomial `k` over `𝔽₂` such that every shift `k * X^n + 1` is divisible by a
cyclotomic polynomial `Φ_m` with `m` odd and greater than 1. -/
def Result : Prop :=
  ∃ k : Polynomial (ZMod 2), ∀ n : ℕ, ∃ m : ℕ, Odd m ∧ 1 < m ∧
    Polynomial.cyclotomic m (ZMod 2) ∣ k * Polynomial.X ^ n + 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:
- **Match.** The English statement says the same thing as the Lean statement: one fixed k in 𝔽₂[X], and for every n ≥ 0 some odd m > 1 with Φ_m dividing k·Xⁿ + 1. The remarks about Φ_{2m} = Φ_m and about factors of X + 1 are commentary and add nothing to the claim. Every n is included. At n = 0 the result requires Φ_m to divide k + 1, which the construction gives through the covering.
- **From the wild part.** The covering is used in a real way. Its residues and moduli become the CRT data, and the moduli being distinct and odd is what makes the Φ_m pairwise coprime. The Result is not a restatement of the hypothesis. It is weaker, because it allows infinitely many unbounded m, and the converse argument only recovers an odd covering when finitely many m are enough. The obvious unconditional candidate k = X^j fails exactly when n + j is a power of 2. I know of no unconditional construction. One caveat: most people expect the Erdős–Selfridge hypothesis to be false. In that case this implication tells us nothing about the Result, and the Result itself remains unsettled.
- **Why it may not be worth keeping.** This is Schinzel's 1967 theorem (Acta Arith. 13, 91–101) carried over to 𝔽₂. Schinzel proved that if there is a covering with distinct odd moduli, then some f in ℤ[x] makes f(x)·xⁿ + 1 reducible for every n. His proof uses the same method: CRT with cyclotomic factors, then placing Φ_m against the residue classes. Reducing mod 2 is routine, and in 𝔽₂ the sign problem disappears, which makes it easier. Jones's "Polynomial variations on a theme of Sierpiński" and Filaseta–Ford–Konyagin build on the same connection. I found no source that states the 𝔽₂ version, but it is a standard transfer and not a new idea.
- **Searches.** I ran three: "odd covering F₂[x] f·xⁿ+1 reducible Sierpiński analogue" (extended), "Schinzel reducibility covering systems odd moduli cyclotomic", and the Hough–Nielsen abstract (arXiv 1703.02133), which does not mention the polynomial connection. The Filaseta notes and the FFK PDF came back as compressed text I couldn't read. So the exact wording of Schinzel's theorem above is from memory, backed by the secondary summaries.

Sources:
- [Schinzel 1967, EuDML](https://eudml.org/doc/204820)
- [Filaseta–Ford–Konyagin](https://ford126.web.illinois.edu/wwwpapers/ffk.pdf)
- [Filaseta seminar notes](https://people.math.sc.edu/filaseta/seminars/illinoistalk0399.pdf)
- [Jones, Polynomial variations on a theme of Sierpiński](https://www.semanticscholar.org/paper/POLYNOMIAL-VARIATIONS-ON-A-THEME-OF-SIERPI%C5%83SKI-Jones/4797c6936ea953fe74df4fc2849d2af36cddc850)
- [USC thesis on Sierpiński polynomials](https://scholarcommons.sc.edu/cgi/viewcontent.cgi?article=7772&context=etd)
- [Hough–Nielsen, arXiv 1703.02133](https://arxiv.org/abs/1703.02133)

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
These two `def`s don't assert anything on their own. Each one only names a proposition. Nothing here claims `Hypothesis` or `Result` is true; that would take a `theorem` or an `axiom`.

## `Hypothesis`

**Literal reading:** there exist:
- a finite set `S` of natural numbers such that every `n ∈ S` is odd (`∃ t, n = 2t+1`) and `1 < n`, so every element is at least 3;
- a function `a : ℕ → ℤ`;

such that for every integer `x` there is some `n` with `n ∈ S` and `x ≡ a n (mod n)`. Here the congruence is `Int.ModEq`, meaning `x % (n:ℤ) = a n % (n:ℤ)`.

**Edge cases and junk:**
- **Empty `S`:** the covering clause would fail at `x = 0`, because `∃ n ∈ ∅` is false. So the statement forces `S ≠ ∅`. The oddness condition alone would allow an empty `S`.
- **Modulus 0 or 1:** excluded by `1 < n`. The degenerate covers `n = 1` (everything is ≡ mod 1) and `n = 0` (≡ mod 0 means equality) can't happen.
- **`a` outside `S`:** `a` is a total function on ℕ. Its values at `n ∉ S` are never used.
- **`a n` not reduced:** `a n` may be any integer, negative or larger than `n`. That costs no generality, because only `a n mod n` matters.
- **Distinct moduli:** this comes from `S` being a `Finset`. Each modulus gets exactly one residue class, so you can't use the same modulus twice with different residues.
- **No other conditions.** There is no lower bound on the smallest modulus, no limit on the size of `S`, and no requirement that each class be needed.
- **Cast:** `(n : ℤ)` is the ordinary injective cast from ℕ to ℤ, so nothing odd happens there.

**In plain English:** "There is a covering system of ℤ whose moduli are distinct, odd and at least 3." That is the Erdős–Selfridge odd covering problem, which is open. The formalization matches the docstring faithfully.

## `Result`

**Literal reading:** there exists a polynomial `k ∈ 𝔽₂[X]` such that for every natural number `n` (including `n = 0`) there is a natural number `m` with `m` odd and `1 < m`, such that `cyclotomic m (ZMod 2)` divides `k * X^n + 1` in `𝔽₂[X]`.

**Edge cases and junk:**
- **No constraints on `k`.** It may be zero or constant, and there is no condition on its degree or on `k(0)`.
- **`k = 0`:** `k·Xⁿ + 1 = 1`. For odd `m > 1`, `Φ_m` is monic of degree `φ(m) ≥ 2`, so it is not a unit and doesn't divide 1. So `k = 0` fails.
- **Characteristic-2 junk:** `k·Xⁿ + 1 = 0` happens exactly when `n = 0` and `k = 1`, because `Xⁿ` is a unit only when `n = 0`, and `1 + 1 = 0` in 𝔽₂. Then every `Φ_m` divides it, so `k = 1` passes `n = 0` vacuously. It still fails at `n = 1`. `X + 1` has root 1, and for odd `m > 1`, `Φ_m(1)` is either 1 or an odd prime, so it is nonzero mod 2.
- **`m` depends on `n`.** Nothing says only finitely many different `m` are used overall, or that the `m` values are distinct.
- **Mathlib's junk value `cyclotomic 0 = 1`** would make the statement trivial. It is excluded by `Odd m ∧ 1 < m`. The even `m` are excluded too, including `m = 2` (`Φ₂ = X + 1`).
- **Reducible `Φ_m`.** `Polynomial.cyclotomic m (ZMod 2)` is the integer `Φ_m` reduced mod 2, and it is often reducible over 𝔽₂. For example, `Φ₇ = (X³+X+1)(X³+X²+1)`. The statement requires divisibility by the whole `Φ_m`, not by one irreducible factor. So it is strictly stronger than "`k·Xⁿ + 1` has a root of odd multiplicative order greater than 1." The docstring's wording, "divisible by a cyclotomic polynomial," is accurate, but the strength is easy to miss.

**An equivalent, more concrete form:**
1. For odd `m`, `Φ_m` is squarefree over 𝔽₂.
2. In `𝔽₂[X]/Φ_m`, the element `X` has order exactly `m`.
3. So `Φ_m ∣ k·Xⁿ + 1` holds exactly when `k ≡ X^{−n} (mod Φ_m)`.
4. For each fixed `m`, the `n` that work therefore form either nothing or one residue class mod `m`. They form a class exactly when `k mod Φ_m` is a power of `X`.

So `Result` says there is a `k` whose residues mod the various `Φ_m` (odd `m > 1`) give residue classes that together cover all of ℕ.

## How the two relate

**`Hypothesis` ⇒ `Result`:**
1. Distinct odd `m` have pairwise coprime `Φ_m` over 𝔽₂, because `X^N − 1` is squarefree for odd `N`.
2. So by the Chinese remainder theorem you can pick `k` with `k ≡ X^{−a_m} (mod Φ_m)` for every `m ∈ S`.
3. Every `n ∈ ℕ ⊂ ℤ` is covered, which gives `Result`.

**The converse is not immediate from the statement:**
- `Result` only needs ℕ covered, not ℤ.
- It doesn't limit the moduli to a finite set; the set of `m` used could be infinite.
- If only finitely many `m` were used, covering ℕ would imply covering ℤ by periodicity, and you would get `Hypothesis` back.
- With infinitely many `m`, that argument breaks down. Ruling the infinite case out would need an extra argument about how often a fixed `k` can be a power of `X` mod `Φ_m`.

**Bottom line:** both statements are faithful to their docstrings. `Hypothesis` is exactly the open odd-covering question. `Result` is at least as weak as `Hypothesis` (it follows from it) and may be strictly weaker, because of the ℕ-only covering and the possibly infinite family of `m`.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:
- **Match.** Result says there is one k in 𝔽₂[X] such that for every n ≥ 0, some whole Φ_m with m odd and m > 1 divides k·Xⁿ + 1. The English "every shift has an odd cyclotomic factor" says exactly that. "Cyclotomic factor" means the whole Φ_m, which can be reducible over 𝔽₂, and Result requires the whole Φ_m too. The English claims nothing more, such as finitely many m or covering ℤ. One small point: the claim reads as "Hypothesis ⇒ Result", not as Result on its own. That is the intended reading.
- **From the wild part.** The odd covering is the only thing that makes the proof work. Through CRT, the residues a_m become the conditions k ≡ X^{−a_m} (mod Φ_m), so the covering is used in full, not plugged in as one trivial case. Distinct odd m give pairwise coprime Φ_m over 𝔽₂ because X^N − 1 is separable for odd N; that is just standard background. No unconditional proof of Result is known. The converse sketch also checks out: for a fixed m, the good n form at most one class mod m, so if only finitely many m are used you get back an odd covering of ℤ.
- **Caveat on strength.** Result may be strictly weaker than the hypothesis, because it allows infinitely many m and only has to cover ℕ. Still, it doesn't follow from known mathematics, and it is not a restatement of the hypothesis.
- **Caveat on value.** This is a direct transfer to 𝔽₂ of Schinzel's 1967 link between covering systems and reducibility of f(x)·xⁿ + 1 over ℤ (Acta Arith. 13). Over ℤ, a polynomial with f(x)·xⁿ + 1 reducible for every n forces an odd covering, under conditions such as f(1) ≠ ±1. Over 𝔽₂ the construction is actually cleaner, because the Φ_m are coprime and 2 = 0. The idea is not new; only the 𝔽₂ setting is. I'd keep it as a tidy formalized transfer of Schinzel's idea, not as a new result. Stating and proving the converse would make it more valuable: if only finitely many m are used, Result implies Hypothesis, which makes the two close to equivalent.
- **Searches.** I ran two: "Sierpiński polynomial F_2[x] odd covering system cyclotomic k x^n+1" and "Schinzel reducibility covering systems odd covering f(x)x^n+1 finite field F_2". Both found the integer version (Schinzel, Filaseta's notes, Filaseta–Ford–Konyagin) and covering systems in 𝔽_q[x] (Wang, arXiv 2308.05378), but nothing on this exact 𝔽₂[X] statement. Sources:
  - [Schinzel 1967, Acta Arith.](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/13/1/96327/reducibility-of-polynomials-and-covering-systems-of-congruences)
  - [Filaseta notes](https://people.math.sc.edu/filaseta/seminars/notes012999.pdf)
  - [Filaseta talk](https://people.math.sc.edu/filaseta/seminars/illinoistalk0399.pdf)
  - [MSRI slides](https://people.math.sc.edu/filaseta/seminars/MSRI2002/MSRIPresentation102002.pdf)
  - [Filaseta–Ford–Konyagin](https://ford126.web.illinois.edu/wwwpapers/ffk.pdf)
  - [arXiv 2308.05378](https://arxiv.org/pdf/2308.05378)
  - [arXiv 2407.15146](https://arxiv.org/html/2407.15146v5)
  - [erdosproblems #7](https://www.erdosproblems.com/7)
