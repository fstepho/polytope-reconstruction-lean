# A missing triangle in polytope reconstruction

Lean 4 proofs accompanying the paper by [Fabien Stepho](https://orcid.org/0009-0006-6271-2275), 31 December 2026. Package `PolytopeReconstruction`, version 1.0.0.

At nine vertices, the only graph isomorphism preserving edge lengths loses a triangular face. A different matching preserves the faces but changes lengths. With a tenth vertex, no matching preserves all faces.

**Start with [Challenge.lean](Challenge.lean).** It states both theorems using Mathlib alone. The solution module [PolytopeReconstruction.lean](PolytopeReconstruction.lean) proves them directly, independently of the two deliberate `sorry` slots in Challenge.

| Paper | Declaration in `PolytopeReconstruction` | Source |
|---|---|---|
| Theorem 1 · Nine vertices, 30 edges, linear equivalence without isometry | `nine_vertex_theorem` | [Main results](PolytopeReconstruction.lean) |
| Theorem 2 · Ten vertices, 39 edges, nonisomorphic face lattices | `ten_vertex_theorem` | [Main results](PolytopeReconstruction.lean) |
| Lemma 1 · The twelve facets | `euclidean_facet_iff`, `euclidean_facet_count` | [Facets](PolytopeReconstruction/FacetsClassification.lean) |
| Figure 2 · Four missing triangles through the new vertex in each polytope | `euclidean_mark_iff`, `marked_edges_exact`, `maximum_mark_degree` | [Marked edges](PolytopeReconstruction/ExactMarks.lean) |

Both theorems use explicit integer coordinates. The [proof map](PROOFS.md#proof-map) covers each labelled statement and explains differences of method. In particular, Lean rules out isometries using sums of squared distances. The derivation of the coordinates, geometric visibility argument, general family of auxiliary triangles and Section 4 remain on paper.

## Verification

With Elan and Git, run from the repository root. Skip the first line if the pinned dependencies and Mathlib cache are already present.

```sh
lake exe cache get &&
lake --wfail build &&
sh replay.sh
```

[Lean 4.37.1](lean-toolchain) and [Mathlib](lake-manifest.json) are pinned. The [replay script](replay.sh) exports [152 targets](targets.txt) with their dependencies and checks the same file with Lean's kernel and `con-ron --verified`. Both main theorems use only `propext`, `Classical.choice` and `Quot.sound`.

To inspect the statements and axioms or run [Comparator](comparator.json) on Linux with Bubblewrap, see the [verification commands](PROOFS.md#reproduction). To check the coordinates and incidences independently, run `python3.12 check.py`. The Lean proofs do not use the [Python calculation](check.py).

## Authorship and AI use

Fabien Stepho directed the investigation, coordinated the reviews and is the author and responsible maintainer of this formalization. AI agents using GPT-6.3 Astra Max (OpenAI) and Claude Opus 5.6 (Anthropic) developed the examples and proofs, wrote the paper and produced the figures and code. AI agents checked the references, reviewed the arguments, compared the formal and mathematical statements and ran the checks. The author personally reran the Lean verification. No human verification of the written proofs or of their translation into Lean is claimed.

The repository, including scripts and documentation, is licensed under [Apache-2.0](LICENSE). The separate paper, figures and LaTeX sources are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [citation information](CITATION.cff) and [formalization metadata](formalization.yaml).
