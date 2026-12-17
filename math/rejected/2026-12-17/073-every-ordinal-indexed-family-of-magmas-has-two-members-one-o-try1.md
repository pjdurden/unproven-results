# Every ordinal-indexed family of magmas has two members, one of which embeds into the other

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [073-every-ordinal-indexed-family-of-magmas-has-two-members-one-o-try1.lean](073-every-ordinal-indexed-family-of-magmas-has-two-members-one-o-try1.lean)

## Result

Let G be any family of magmas indexed by all ordinals, where a magma is a type with a binary operation. Then there are two different indices i ≠ j and an injective map from G i to G j that preserves multiplication. So no proper class of magmas can be pairwise non-embeddable. Groups, monoids and rings with their multiplication are magmas, so every proper class of groups also contains two members where one maps injectively and multiplicatively into the other.

## How it follows from the hypothesis

1. **Encoding.** A magma X becomes a structure with one binary relation R. Its carrier has three kinds of nodes:
   - element nodes `el a`;
   - pair nodes `pr x y`;
   - product nodes `pd x y`.

   R holds in exactly these cases:
   - `el a R el a` (only element nodes have self-loops);
   - `el x R pr x y`;
   - `pr x y R el y`;
   - `pr x y R pd x y`;
   - `pd x y R el (x*y)`.
2. **Getting an embedding between two encodings.** Let E(i) be the encoding of G i, and let S be the range of E.
   - If S is set-sized, the map i ↦ E(i) cannot be injective, because the ordinals are not set-sized. So E(i) = E(j) for some i ≠ j, and the identity elementary embedding gives a map between them.
   - If S is not set-sized, the hypothesis gives E(i) ≠ E(j), which forces i ≠ j, and an elementary embedding φ from E(i) into E(j).
3. **Element nodes.** φ preserves R and is injective. An element node has a self-loop, so its image also has one, and only element nodes do. So φ(el a) = el(f a) for some function f, and f is injective.
4. **Pair nodes.** The edge `el x R pr x y` sends the image of `pr x y` to a node that receives an edge from `el (f x)`. That node is either `el (f x)` or a pair node with first coordinate f x. It cannot be `el (f x)`: that node is already the image of `el x`, and φ is injective. The edge `pr x y R el y` then fixes the second coordinate. So φ(pr x y) = pr (f x) (f y).
5. **Product nodes.** In the same way, the edge `pr x y R pd x y` together with injectivity gives φ(pd x y) = pd (f x) (f y).
6. **Multiplication.** The edge `pd x y R el (x*y)` carries over to an edge into `el (f (x*y))`, so f(x*y) = f x * f y. This makes f an injective magma homomorphism.

## Why the hypothesis is needed

Without Vopenka's principle it is consistent that there is a proper class of graphs with no embeddings between different members. One such situation is when the universe of small types is the first inaccessible level, where the principle fails. Turning each such graph into a magma gives an ordinal-indexed family of magmas with no injective homomorphisms between different members. So the Result cannot be proved from the base theory alone. The proof above uses the hypothesis exactly once, to get one embedding between two encoded magmas.

```lean
/-- Every ordinal-indexed family of magmas contains two members (at different
indices) such that the first embeds into the second by an injective
multiplicative map. -/
def Result : Prop :=
  ∀ (G : Ordinal.{0} → Type) [∀ i, Mul (G i)],
    ∃ i j : Ordinal.{0}, i ≠ j ∧ ∃ f : G i →ₙ* G j, Function.Injective f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches the Lean `Result`. In Lean the family is indexed by `Ordinal.{0}`, which is a proper class relative to `Type`. The Lean statement asks for two different indices i ≠ j and an injective `MulHom` G i →ₙ* G j. For magmas, an injective multiplicative map is the usual notion of embedding. The members at i and j may be the same magma, so a constant family satisfies the claim trivially. That fits the English "two members" as long as it is read as "two indexed members". The surrounding text also mentions groups and rings, but that is a corollary and not part of the claimed sentence.
- **FROM_WILD.** The Result is one of the textbook forms of Vopěnka's principle (VP) and adds nothing to it. VP is standardly stated for every signature: in any proper class of structures of a common type, one member elementarily embeds into another. Magmas form such a class with one binary function symbol. So the Result is VP restricted to a single signature and with "elementary embedding" weakened to "embedding". The binary-relation version used here is the "no rigid proper class of graphs" form. Getting from it to an arbitrary finitary signature by a gadget encoding is the standard argument in Adámek–Rosický, Ch. 6. The Lean proof is a correct, careful instance of that coding, but it does not use VP in any non-trivial way: it states a special case and proves the routine coding. It does depend on the strong part of the hypothesis, since without VP it can fail. But the referee rules say to answer NO for "a restatement or special case", and this is a special case.
- **NOVELTY.** Searched: "Vopěnka's principle equivalent every proper class of structures one embeds into another any signature Adámek Rosický".
  - Wikipedia lists the statement for every signature and every proper class of structures in that signature as an equivalent of VP, citing Kanamori and Adámek–Rosický.
  - Hamkins (arXiv 1606.03778) states VP in this form for first-order structures in a common language.
  - Adámek–Rosický, *Locally Presentable and Accessible Categories* (1994), Ch. 6 covers the graph and arbitrary-signature forms and the full-embedding-of-Ord equivalents. I am going by secondary citations for this one and did not open the book.
- **Verdict:** not worth keeping. It is a known special case of VP's standard equivalent forms, and the proof only does the standard coding of a signature into graphs.

Sources:
- [Vopěnka's principle – Wikipedia](https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle)
- [Hamkins, The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme (arXiv 1606.03778)](https://www.arxiv.org/abs/1606.03778)
