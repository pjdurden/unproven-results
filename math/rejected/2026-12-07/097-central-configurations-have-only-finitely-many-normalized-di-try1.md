# Central configurations have only finitely many normalized distance tables

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [097-central-configurations-have-only-finitely-many-normalized-di-try1.lean](097-central-configurations-have-only-finitely-many-normalized-di-try1.lean)

## Result
Fix any number of bodies n and any positive masses. For a planar configuration x, form its normalized mutual-distance table: entry (i, j) is ‖x i − x j‖ divided by the sum of all mutual distances. The Result says that, as x ranges over every central configuration for those masses, only finitely many such tables occur.

So the hypothesis allows only finitely many values of each ratio of mutual distances, such as ‖x0−x1‖ / ‖x0−x2‖. It also means the shape cannot be varied continuously while the configuration stays central.

## How it follows from the hypothesis
1. A similarity has the form x i = a·R(y i) + b, with a ≠ 0, R a linear isometry and b a translation. Under it every mutual distance gets multiplied by the same factor: ‖x i − x j‖ = |a|·‖y i − y j‖. This uses ‖R v‖ = ‖v‖ (lemma `norm_sub_of_similar`).
2. So the sum of all mutual distances also gets multiplied by |a|. Since |a| ≠ 0, the factor cancels in every normalized entry, and similar configurations have the same distance table (lemma `distShape_similar`).
3. The hypothesis gives a finite set S such that every central configuration is similar to some member of S.
4. By step 2, the table of each central configuration equals the table of its representative in S. The set of tables therefore lies inside the image of S under the table map, which is finite.

## Why the hypothesis is needed
Without the hypothesis, the Result is not known to hold. For general n, nobody has ruled out a continuum of non-similar central configurations. Such a family would give infinitely many different distance tables, because the table determines the configuration up to similarity. Finiteness has been proved only in special cases, such as collinear configurations (Moulton) and n ≤ 4 (Hampton and Moeckel). The general statement is open, so the Result cannot be proved outright with current knowledge. In the proof, the hypothesis supplies the finite set S of step 3, which is the only source of finiteness.

```lean
/-- Normalized mutual-distance table of a configuration: each mutual distance divided
by the sum of all mutual distances. -/
def distShape {n : ℕ} (x : Fin n → Plane) : Fin n → Fin n → ℝ :=
  fun i j => ‖x i - x j‖ / ∑ k, ∑ l, ‖x k - x l‖

/-- For positive masses, central configurations realize only finitely many
normalized distance tables. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {D : Fin n → Fin n → ℝ | ∃ x : Fin n → Plane,
        IsCentralConfiguration m x ∧ distShape x = D}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text describes the Result correctly: for each n and each choice of positive masses, central configurations give only finitely many normalized distance tables. The extra comment, that the shape can't vary continuously, follows directly. There are two small problems in the commentary, and neither changes the claim. First, the "n ≤ 4 (Hampton–Moeckel)" credit is loose: Hampton and Moeckel did n = 4, and the small cases n ≤ 3 were known much earlier. Second, the text leaves out Albouy–Kaloshin's generic n = 5 result. The edge cases are harmless. For n ≤ 1 the sum of distances is 0 and Lean defines x/0 as 0, so the table is the all-zero table.
- **From the wild part: no.** The Result is just the Hypothesis restated through a map that is unchanged by similarity. The proof only says that S is finite, so its image under `distShape` is finite. The writeup itself admits the map loses almost nothing: for distinct points, the distance table determines the configuration up to similarity. That makes the Result essentially equivalent to the Hypothesis (one direction needs a little extra care with reflections and scale). It adds no new mathematics. The Hypothesis is used in full, but only as a repackaging, with a two-line lemma showing distances scale by |a|. This counts as "a restatement or special case," so the answer is NO.
- **Novelty: known.** Writing Smale's 6th problem in terms of mutual distances is the standard approach. Albouy–Kaloshin and Jensen–Leykin both work with mutual distances because they are invariant under rotation, and Dias puts the distances of central configurations in a determinantal variety. Finitely many central-configuration classes and finitely many distance tables are treated as the same statement throughout this literature.
- **Searches.** I ran one search: "finiteness central configurations mutual distances Albouy Kaloshin Smale sixth problem". It also turned up an unrefereed 2026 Zenodo page claiming a full solution. I could not verify it, and it doesn't change this verdict.
- **Verdict: not worth keeping.** It is a direct restatement of the open problem in different coordinates.

Sources:
- [Smale's 6th problem for generic masses (Jensen–Leykin)](https://arxiv.org/html/2301.02305v2)
- [Smale's sixth problem for five bodies in the plane, formalized in Lean](https://arxiv.org/pdf/2610.13100)
- [Dias, mutual distances of central configurations](https://pdf.arxiv.org/pdf/1508.06593)
- [Chang–Chen, toward six bodies](https://web3.arxiv.org/pdf/2303.02853)
- [Smale's problems – Wikipedia](https://en.wikipedia.org/wiki/Smale%27s_problems)
- [Zenodo claim (unverified)](https://zenodo.org/records/19203285/files/smale6_visualization.html)
