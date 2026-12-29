# A sharp bound for independent domination

Let M contain exactly the vertices of maximum degree in a finite simple graph G of order n. Suppose M is independent and the independence number of the induced graph on its complement is two. Write i(G) for the least size of an inclusion-maximal independent set.

* We prove 128 i(G) ≤ 256 + 3 n.
* Connected examples attain equality at exactly the positive multiples of 384.
* The least order for i(G) ≥ 3 in this class is 45. At that order there must be nine maximum-degree vertices, each of degree 24.

See [Theorem.md](Theorem.md) for proofs, sources, comparison with known constructions and the map from formal declarations to results. The restricted extremal question arises from a previously disproved conjecture. We make no claim to the first counterexample or to priority for the 45-vertex construction.

## Local verification

Use the Lean version pinned in lean-toolchain. Run `lake build Solution` to check the proofs, and `lake build Challenge` to prepare the independent comparison specification. Only Std is required. The declarations and permitted axioms are listed in [comparator.json](comparator.json). The six statement holes in [Challenge.lean](Challenge.lean) are confined to the specification. [Solution.lean](Solution.lean) imports neither it nor any code derived from the holes.

## Methods and scope

OpenAI Codex (GPT-6) and native agents developed mathematical arguments, performed literature searches and adversarial reviews, wrote the Lean code and prepared the exposition. AI review and local machine verification do not constitute human peer review. The manuscript distinguishes the earlier constructions from the present upper bound and associated equality results. No code from the cited formalizations is imported.
