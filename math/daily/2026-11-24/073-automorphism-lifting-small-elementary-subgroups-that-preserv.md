# Automorphism-lifting small elementary subgroups that preserve an arbitrary invariant

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed
The background theory is GBC (Gödel-Bernays class theory with global choice).

Vopenka's principle (VP), in the form used here: if L is a finite signature of binary relation symbols and K is a proper class of L-structures (each with a set as universe), then there are distinct M, N in K and an elementary embedding of M into N. "Class" means any class of the GBC model.

## Result
Let I be a set, and let c be any class function from the class of all groups to I that is constant on isomorphism classes. No definability or continuity of c is required.

**Theorem (assuming VP).** There is a cardinal κ, depending only on c, such that every group G has a subgroup H with |H| < κ and all of the following:

1. H is an elementary subgroup of G.
2. c(H) = c(G).
3. There is a map e: Aut(H) → Aut(G) that is an elementary embedding of groups and satisfies e(σ)|_H = σ for all σ in Aut(H). So all automorphisms of H extend to G simultaneously and homomorphically.
4. For σ in Aut(H), e(σ) is inner in G if and only if σ is inner in H, and the induced map Out(H) → Out(G) is a well-defined elementary embedding of groups.

## Why it matters
The ordinary Löwenheim-Skolem theorem gives small elementary subgroups H, but provides no extension of automorphisms of H to G and no control over an arbitrary invariant. Here one bound κ serves all groups. The invariant c can be anything set-valued. For example, c(G) can record the truth values of any set of isomorphism-invariant class properties, such as simplicity, being free, or the vanishing of given cohomology groups.

One consequence: take any isomorphism-invariant class 𝒫 of groups, let c be its indicator function, and fix κ as in the theorem. If every H in 𝒫 with |H| < κ has a nontrivial outer automorphism, then so does every G in 𝒫.

## Logic
Write M → N for "M elementarily embeds into N".

1. **Basis lemma.** Let K be a class of L-structures, with L a finite binary signature. Then there is a set S ⊆ K such that every N in K satisfies M → N for some M in S. If K is a set, take S = K. Otherwise suppose no such S exists.

2. By recursion on ordinals, using global choice, pick M_α in K such that M_β → M_α fails for every β < α. This is possible because the set {M_β : β < α} is not a basis. The M_α are pairwise non-isomorphic, since an isomorphism is an elementary embedding.

3. Fix α and let D(α) = {β : M_β → M_α}. If β is in D(α), then |M_β| ≤ |M_α|. Up to isomorphism, there is only a set of L-structures of size at most |M_α|. Since the M_β are pairwise non-isomorphic, D(α) is a set.

4. Define f recursively on ordinals: f(ξ) is the least ordinal strictly greater than every f(η) and every element of D(f(η)), for all η < ξ. Then f is strictly increasing. Let η < ξ. By step 2, M_f(η) → M_f(ξ) fails. Since f(ξ) is not in D(f(η)), M_f(ξ) → M_f(η) also fails.

5. Hence {M_f(ξ) : ξ an ordinal} is a proper class of L-structures with no elementary embedding between distinct members. This contradicts VP and proves the basis lemma.

6. **Coding.** For a group G, let A = Aut(G), and let G* be the structure whose universe is the disjoint union of G, A, G×G and A×G. It has five binary relations:
   - U_G and U_A, the identity relations on G and on A.
   - P_1(p, x) and P_2(p, y), for p a pair with first coordinate x and second coordinate y.
   - R(p, z), which holds if p = (a, b) is in G×G and z = ab, or if p = (σ, g) is in A×G and z = σ(g).

   The following are definable by formulas without parameters, the same formulas for all G: the sets G and A, the product of G, the evaluation map (σ, g) ↦ σ(g), and the product of A. For the last, στ = ρ if and only if ρ(g) = σ(τ(g)) for all g in G.

7. **Choosing κ.** For each i in I, let K_i = {G* : c(G) = i}. By the basis lemma, choose a set S_i ⊆ K_i as in step 1, by choice over i in I. The collection {S_i : i in I} is a set by replacement. Let κ be a cardinal greater than |H_0| for every group H_0 with H_0* in some S_i. (The group H_0 is recovered from H_0* up to isomorphism by step 6, so this bound is well defined.)

8. **Descending from G.** Let G be a group and i = c(G). There is a group H_0 with H_0* in S_i, c(H_0) = i, |H_0| < κ, and an elementary embedding J: H_0* → G*. By step 6, J restricts to maps j: H_0 → G and e_0: Aut(H_0) → Aut(G). Each is an elementary embedding of groups, because G and Aut(G) with their group operations are definable by uniform parameter-free formulas. Since evaluation is also so definable, e_0(σ)(j(h)) = j(σ(h)) for all σ in Aut(H_0) and h in H_0.

9. Let H = j(H_0). Then H is an elementary subgroup of G and |H| < κ. Since H is isomorphic to H_0, c(H) = c(H_0) = i = c(G). This proves claims 1 and 2.

10. For σ in Aut(H), define e(σ) = e_0(j⁻¹σj). As σ ↦ j⁻¹σj is an isomorphism Aut(H) → Aut(H_0), the map e is an elementary embedding of groups. For h in H, put h_0 = j⁻¹(h). Then e(σ)(h) = e_0(j⁻¹σj)(j(h_0)) = j((j⁻¹σj)(h_0)) = σ(h). This proves claim 3.

11. The statement "σ is inner" is the first-order formula "there is g in U_G such that σ(x) = gxg⁻¹ for all x in U_G". Hence J preserves and reflects it, and transporting along j shows that e(σ) is inner if and only if σ is inner. So Inn(G) is definable in G* without parameters, and Out(G) = Aut(G)/Inn(G) is interpretable in G* by formulas independent of G. Each formula about classes [σ_1], ..., [σ_n] in Out translates to a formula about σ_1, ..., σ_n in G*, and J preserves and reflects the latter. Thus [σ] ↦ [e(σ)] is well defined and is an elementary embedding Out(H) → Out(G). This proves claim 4.

12. **The stated consequence.** If G is in 𝒫, choose H as in the theorem. Then c(H) = c(G), so H is in 𝒫, and |H| < κ. By assumption Out(H) is nontrivial, and it embeds in Out(G). So Out(G) is nontrivial.

## Where the hypothesis is used
VP is used only in step 5, to rule out a proper class of pairwise non-embeddable structures. It is applied to the classes K_i, which depend on the arbitrary class function c. Its output, the basis sets S_i, gives the uniform κ in step 7 and the embedding J in step 8.

## Extra inputs
- GBC, including global choice: assumed as the background theory. Global choice is used for the recursion in step 2.
- Recursion on ordinals for classes, where each step is determined by a set of earlier values: standard in GBC.
- For each cardinal λ, there is only a set of isomorphism types of L-structures of size at most λ: standard.
- Parameter-free interpretations transfer along elementary embeddings: standard, by translation of formulas.

## Weakest step
The most delicate point is the choice of formulation. VP is stated for finitely many binary relations and arbitrary GBC classes, with global choice available for step 2. If one insists on a single binary relation, the five relations must first be coded into one by a standard graph coding, which is not carried out here. I have not determined whether full VP is necessary for the theorem. For a fixed, simply definable c, weaker large cardinals may suffice, so the role of VP is clearest when c is arbitrary. The basis lemma resembles known weak-initiality consequences of VP. I have not seen the group-theoretic theorem stated, but I have not made a literature search.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

I found no error in the main proof. The only point needing scrutiny is the form of VP (first item).

**Findings by step**

- **Hypothesis form.** The submission uses VP for finite signatures of binary relations. The prompt says "structures of the same binary-relation type", which covers this reading. Wikipedia's main sentence is about classes of single binary relations, but the same page lists "any signature Σ and any proper class of Σ-structures" as equivalent. The hypothesis is therefore not strengthened. If one insists on a single relation, the uncarried-out coding is standard: structures in a finite signature are interpretable in graphs (for example Hodges, *Model Theory*, Thm 5.5.1; cited from memory, not checked). The author should cite this explicitly.
- **Background theory.** GBC with global choice is stated openly. VP quantifies over classes, so a class theory is needed. For an arbitrary c, the second-order principle is the right form, because the first-order scheme only covers definable classes (Hamkins).
- **Steps 1–2.** Correct. If K has no set basis, {M_β : β<α} is never a basis, so M_α exists. The recursion quantifies only over sets, since satisfaction for set structures is definable from sets. It is therefore legitimate in GBC. An isomorphism would be a forbidden embedding, so the M_α are pairwise non-isomorphic.
- **Step 3.** Correct. Elementary embeddings are injective, so there are only set-many isomorphism types below |M_α|. Each type occurs at most once, so D(α) is a set.
- **Steps 4–5.** Correct. For η<ξ, f(η)<f(ξ) excludes M_f(η) → M_f(ξ), and f(ξ) ∉ D(f(η)) excludes the reverse. Distinct indices give non-isomorphic structures, so this is a proper class and contradicts VP.
- **Step 6.** Correct. U_G and U_A define the two sorts. P_1, P_2 and R define multiplication on G and evaluation uniformly, with no parameters. Automorphisms are determined by their values, so composition in Aut(G) is definable. Crucially, G* contains all of Aut(G), which is why the sort A of H_0* is all of Aut(H_0).
- **Step 7.** Correct. "S is a set and a basis for K_i" is first-order in the class c, so choice and replacement over the set I apply. Empty K_i and set-sized K_i cause no problem. κ depends on c and the fixed global well-order.
- **Steps 8–9.** Correct. J preserves the definable sorts and operations. Hence j and e_0 are elementary, and e_0(σ)(j(h)) = j(σ(h)). Since H = j(H_0) ≅ H_0, c(H) = i.
- **Step 10.** Correct. Here j is an isomorphism H_0 → H, so conjugation is an isomorphism Aut(H) → Aut(H_0). The extension computation is right.
- **Step 11.** Correct. Innerness and Out(G) are handled by uniform parameter-free formulas. Equality in Out is σ⁻¹τ ∈ Inn, so the induced map is well defined, injective and elementary.
- **Step 12.** Correct.

**Use of the hypothesis and triviality**

- VP is genuinely used in step 5. Ordinary Löwenheim–Skolem applied to G* does not suffice: the A-sort of a small elementary substructure need not be all of Aut(H).
- The result is not a restatement of VP, but it is a fairly direct application. The basis lemma is folklore. The method is essentially the known link between VP and Löwenheim–Skolem–Tarski numbers for abstract logics, specialized to groups with their automorphism groups. The contribution is modest but not vacuous.
- The submission's statement that it has not shown full VP necessary is appropriate. I did not check its remark that weaker cardinals may suffice for simply definable c.

**Searches**

I searched for:
- VP with elementary subgroups and Aut(H) → Aut(G) extension
- VP with Löwenheim–Skolem–Tarski numbers and structural reflection
- supercompactness or second-order Löwenheim–Skolem with groups and Out(G)

I did not find the group-theoretic theorem stated. I read the Wikipedia page through a fetch summary. The other items below come from search-result summaries only, not a full reading.

**Closest prior work**

- VP and its equivalent forms, including the arbitrary-signature form: https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle
- Stavi's result, as reported there: VP is equivalent to every abstract logic having a Löwenheim–Skolem–Tarski number: https://arxiv.org/pdf/2411.17568 (closest general result)
- Löwenheim–Skolem numbers for class logics and weak VP: https://arxiv.org/pdf/2604.21678
- Structural reflection as restricted VP: https://arxiv.org/pdf/2007.14718
- VP, A-extendibles and small orthogonality classes: https://arxiv.org/pdf/1101.2792
- VP principle versus scheme: https://arxiv.org/pdf/1606.03778
- VP and orthogonality classes in the category of groups (a different theorem): https://arxiv.org/pdf/0912.0510

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:

**Independent derivation.** The natural route is to expand G to a structure containing all of Aut(G) as a sort and apply VP in its structural-reflection form to each class {G* : c(G) = i}. A small member then embeds elementarily into G*. Elementarity on both sorts, plus preservation of evaluation, gives simultaneous extension of automorphisms. This is the argument claimed.

**Hypothesis.**
- The formulation "distinct M, N in K with M → N" for a finite binary signature agrees with "structures of the same binary-relation type".
- Wikipedia's core statement uses a single binary relation, and it also lists the form for any signature Σ. So this is not a strengthening.
- I checked that the coding the author omits is routine:
  - Add tags t_0, …, t_5, the only looped points, linearly ordered by E.
  - Add a point r for each instance (x,y) ∈ R_k, with t_k E r, x E r and r E y (k = 1, …, 5).
  - Then the tags are the looped points. The r-points are the non-loops with a tag in-neighbour. The original universe is the set of remaining non-loops. Every R_k is uniformly definable without parameters.
  - An elementary embedding of codes therefore restricts to one of the original structures.
- GBC is stated openly as the background theory. It is the usual setting for VP over arbitrary classes, so I do not count it as a hidden hypothesis.

**Steps.**
1. Basis lemma: the set case is trivial, including K empty.
2. The recursion is legitimate. "M ∈ K and M_β ↛ M for all β < α" is first-order in the class K and the earlier set sequence, since → between set structures is a set-level relation. A failing candidate exists because {M_β : β < α} is a set and so is not a basis. Non-isomorphism is correct.
3. D(α) is a set: the map from D(α) to isomorphism types of size ≤ |M_α| is injective into a set.
4. f exists and is strictly increasing. For η < ξ, f(η) < f(ξ) gives M_f(η) ↛ M_f(ξ) by step 2. Since f(ξ) exceeds every element of D(f(η)), M_f(ξ) ↛ M_f(η).
5. The M_f(ξ) are pairwise distinct, so they form a proper class with no embedding between distinct members. This contradicts VP.
6. The coding is correct:
   - U_G and U_A separate the sorts. Each pair point is determined by its coordinates, so the group product and evaluation are definable.
   - Composition is definable because automorphisms are determined by their values (faithful action).
   - G* determines G up to isomorphism, so c(H_0) = i is well defined even if a code arises from more than one group.
7. "S is a basis for K_i" quantifies only over sets, with class parameters. Choosing i ↦ S_i, replacement, and the supremum all work. An empty K_i gives S_i = ∅. Taking the least such κ makes it depend only on c.
8. J maps U_G to U_G and U_A to U_A and is elementary on relativised formulas. The identity e_0(σ)(j(h)) = j(σ(h)) is correct.
9. H = j(H_0) is an elementary subgroup, H ≅ H_0, and |H| < κ.
10. Conjugation by j is an isomorphism Aut(H) → Aut(H_0). The calculation of e(σ)(h) is correct.
11. Innerness is parameter-free definable, so it is preserved and reflected. Out is uniformly interpretable, with equality being the Inn-coset relation. This gives well-definedness, injectivity and elementarity of Out(H) → Out(G).
12. The consequence is immediate from c(H) = c(G) and the injection Out(H) → Out(G). It also holds vacuously if 𝒫 has no members of size < κ, since the theorem then forces 𝒫 = ∅.

**Counterexample search.** I tested edge cases: finite groups (H = G is forced, since an elementary subgroup of a finite group is the whole group, and κ is infinite whenever arbitrarily large finite groups need representation), trivial G, constant c, and I empty (vacuous). None fails. The result is not a plain Löwenheim–Skolem statement, because J is defined on the full Aut(H_0). An ordinary elementary substructure of G* need not contain all automorphisms of its group part.

**Novelty.** I ran three web searches and one page fetch. I found no statement of this group-theoretic theorem. I did not read the papers below in full, so this is a limited search. The result is a fairly direct application of known ideas, and the basis lemma is essentially the structural-reflection form of VP. The closest items found were:
- Bagaria's structural reflection: "Large cardinals as principles of Structural Reflection", https://arxiv.org/pdf/2107.01580
- Stavi's theorem, equating VP with every abstract logic having an LST number, as reported in search results for https://arxiv.org/pdf/2411.17568

Sources:
- [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle)
- [Large cardinals as principles of Structural Reflection](https://arxiv.org/pdf/2107.01580)
- [Weak compactness cardinals for strong logics](https://arxiv.org/pdf/2411.17568)
- [The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme](https://arxiv.org/pdf/1606.03778)
- [On colimits and elementary embeddings](https://arxiv.org/pdf/1202.5215)
- [nLab: Vopěnka's principle](https://ncatlab.org/nlab/show/Vop%C4%9Bnka's+principle)
