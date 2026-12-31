# A missing triangle in polytope reconstruction · Proof guide

[Overview](README.md) · [Proof map](#proof-map) · [Statement review](#statement-review) · [Exact calculation](#exact-calculations-outside-lean) · [Compared versions](#compared-versions)

## Reproduction

The directory containing this file is the package root. With Elan, Git and the pinned dependencies available, run

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import PolytopeReconstruction
#print PolytopeReconstruction.SameData
#print PolytopeReconstruction.FacePoset
#print PolytopeReconstruction.nine_vertex_theorem
#print PolytopeReconstruction.ten_vertex_theorem
#print axioms PolytopeReconstruction.nine_vertex_theorem
#print axioms PolytopeReconstruction.ten_vertex_theorem
#check PolytopeReconstruction.triangle_via_cycle
#check PolytopeReconstruction.fixed_pairs_of_scalene_midpoints
#check PolytopeReconstruction.path_triangle
#check PolytopeReconstruction.path_obstruction
#check PolytopeReconstruction.euclidean_facet_iff
#check PolytopeReconstruction.euclidean_facet_count
#check PolytopeReconstruction.common_facet_count
#check PolytopeReconstruction.nine_b_triangle
#check PolytopeReconstruction.euclidean_mark_iff
#check PolytopeReconstruction.marked_edges_exact
#check PolytopeReconstruction.maximum_mark_degree
#print axioms PolytopeReconstruction.euclidean_facet_iff
#print axioms PolytopeReconstruction.euclidean_mark_iff
LEAN
```

The first command fetches cached dependencies on a fresh installation. [Lean 4.37.1](lean-toolchain), the [Lake configuration](lakefile.toml) and the [manifest](lake-manifest.json) fix the build, including Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. No sibling project, data file, Python program or external solver is needed. Warnings are errors in the library.

### Two checks with different scopes

1. **Proof replay.** From the package root, run `sh replay.sh` after building the library. It exports the [152 targets](targets.txt) with their dependencies, including the 120 declarations in the proof map. It replays the same read-only export with Lean and `con-ron` in verified mode. The script prints the file digest and fails if it changes between checks. It requires the pinned toolchain and either `shasum` or `sha256sum`. The two main theorems use only `propext`, `Classical.choice` and `Quot.sound`.
2. **Statement comparison.** [The configuration](comparator.json) selects exactly Theorems 1 and 2. [Challenge](Challenge.lean) imports Mathlib alone and repeats the definitions and statements. Its two deliberate `sorry` slots stand for the proofs to compare. The solution module is [PolytopeReconstruction](PolytopeReconstruction.lean) itself. It never imports Challenge. Build them separately, since they declare the same names. The library and its dependencies supply the proofs without any open slots.

On Linux with working Bubblewrap and user namespaces, run the last command in a fresh copy. Building Challenge alone checks only that the statements elaborate and gives two expected warnings.

```sh
lake build Challenge
lake comparator --json
```

## Proof map

The reference is Martin Winter, [*Rigidity, Tensegrity, and Reconstruction of Polytopes Under Metric Constraints*, IMRN 2024 (9), 7721–7747](https://doi.org/10.1093/imrn/rnad298), first published online on 21 December 2023. Numbers follow IMRN. The combinatorial question is 5.8 in [arXiv v1](https://arxiv.org/pdf/2302.14194v1#page=23) and 5.7 in [v2](https://arxiv.org/pdf/2302.14194v2#page=23). Published Question 5.8 asks about additional face shapes.

| Winter | Manuscript | Formal conclusion |
|---|---|---|
| §1.1 and Conjecture 1.1 | Theorem 1, `thm:nine` | `PolytopeReconstruction.nine_vertex_theorem` proves `SameData p allowed 30` and uniqueness of the length-preserving graph isomorphism. The last conjunct quantifies over all permutations of the nine labels. It assumes preservation of adjacency in both directions for distinct vertices and equality of lengths on edges only. The theorem rules out **every bijective isometry** between the hulls, proves linear equivalence and supplies an order isomorphism of their faces. The hulls have exactly six common vertices, all fixed by the graph isomorphism. The first three span exposed segments in pairs on both sides and an exposed triangle only in $P$. |
| §5.6, Question 5.7 | Theorem 2, `thm:ten` | `PolytopeReconstruction.ten_vertex_theorem` proves `SameData p10 allowed10 39` under the identity labelling and rules out **every order isomorphism** of the face lattices. Forgetting the radii and interior origin gives the data in the question. No compatibility with a given labelling or metric is imposed on the excluded isomorphisms. |

The paper uses any scalene triangle with centroid zero for Theorem 1 and any nondegenerate centred triangle for Theorem 2. Lean takes $z_0=(1,0)$, $z_1=(0,2)$ and $z_2=(-1,-2)$. This suffices for the existential statements. The extension to the whole family, including the isosceles comparison, is on paper. Already at nine vertices the unique length-preserving graph isomorphism fails to preserve faces. Ten vertices rule out an abstract isomorphism of face lattices as well. One example with both dimensions five suffices for Conjecture 1.1 even though Winter allows different dimensions. Nonisometry excludes an orthogonal identification in particular. Neither theorem assumes a rigidity result.

The introduction cites the result of [Blind and Mani-Levitska](https://doi.org/10.1007/BF01830678) (Perles's conjecture on p. 287 and Theorem 2 on p. 296) and [Kalai's proof](https://doi.org/10.1016/0097-3165(88)90064-7). For two simple polytopes the given graph isomorphism extends to the faces. Combining this with Winter's Theorem 4.7 and Corollary 4.10 gives uniqueness for two simple polytopes with the prescribed data. Winter notes the case of two polytopes of dimension at most three just after Theorem 4.7 (§4.4). The discussion of Theorems 4.4 and 4.5 specializes them to equal measurements. Central symmetry requires corresponding antipodal pairs about the origin. Local uniqueness concerns sufficiently close embeddings in the original dimension. These background results are cited only.

### What the declarations mean

- `PolytopeReconstruction.SameData` uses the same index on both sides for all measurements and incidences of the graph. The index types are `Fin 9` and `Fin 10`. In order, labels 0–2 are the $a_i$, 3–5 the $b_i$, 6–8 the $m_i$ and 9 is $s$. The Boolean `false` selects $P$ or $P^+$ and `true` selects $Q$ or $Q^+$. For both choices the list is injective, its range is exactly the set of extreme points, zero is in the ambient interior and the affine span is the whole space.
- The metric space is `PolytopeReconstruction.E5`, defined as `EuclideanSpace ℝ (Fin 5)`. Coordinates in `Vec` serve for dot products and linear inequalities. The continuous linear equivalence `PolytopeReconstruction.euclid` transports the hulls, interior and extreme points. [Euclidean.lean](PolytopeReconstruction/Euclidean.lean) proves `PolytopeReconstruction.norm_sq` and `PolytopeReconstruction.dist_sq`. The endpoints of the proof use actual Euclidean norms and distances.
- Each hull satisfies `Convexity.IsPolytope ℝ`, the finite-hull definition in [Martin Winter's Mathlib module](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Geometry/Convex/Polytope/Basic.lean#L77-L117). Winter leads [Polyhedra in Lean](https://martinwintermath.github.io/research/lean-polyhedra.html). We use the definitions already in Mathlib. With the module convex structure, [Polytope.lean](PolytopeReconstruction/Polytope.lean) proves `PolytopeReconstruction.convexity_iff` and `PolytopeReconstruction.hull_eq` between the two hull APIs. Then `PolytopeReconstruction.finite_isPolytope` applies `Convexity.IsPolytope.convexHull_of_finite`. The vertex and edge assertions need separate proofs.
- `PolytopeReconstruction.FacePoset` orders *all* `IsExposed ℝ` subsets of a hull by inclusion. This is the manuscript's face convention, including the empty set and the whole hull (zero functional). An order isomorphism preserves all meets and joins. The finite certificates record a singleton when both indices coincide. `SameData` uses the exposed-segment equivalence only for **distinct** indices and counts each edge once, with $i<j$.

### From supporting functions to faces

| Paper | Formal proof |
|---|---|
| `sec:nine`, `par:edges` and `sec:ten`, zeros on the lists | Subtracting a linear functional from its maximum gives the paper's nonnegative affine function. [Faces.lean](PolytopeReconstruction/Faces.lean) proves `PolytopeReconstruction.exposed_eq_hull` and `PolytopeReconstruction.vertices_eq_range`. With injectivity and exact extremality, `PolytopeReconstruction.mem_subhull_iff` recovers the labels in each subhull. |
| Edges and triangular faces in both examples | `PolytopeReconstruction.segment_exposed_iff` and `PolytopeReconstruction.triple_exposed_iff` work in both directions. `PolytopeReconstruction.triple_not_collinear` separately excludes collinearity of three distinct vertices. [Transports.lean](PolytopeReconstruction/Transports.lean) supplies `PolytopeReconstruction.euclidean_edge_iff`, `PolytopeReconstruction.euclidean_subhull_iff` and `PolytopeReconstruction.euclidean_face_order`. |
| `par:labels` and `par:missing`, unlabelled face lattices | [FaceLattice.lean](PolytopeReconstruction/FaceLattice.lean) identifies the inclusion order on label sets with that on geometric faces via `PolytopeReconstruction.index_order` and `PolytopeReconstruction.face_order`. In [FaceOrder.lean](PolytopeReconstruction/FaceOrder.lean), `PolytopeReconstruction.induced_permutation` recovers the permutation from the singleton faces and shows it acts on all face sets. |

### Nine vertices

| Label | Evidence and proof differences |
|---|---|
| `eq:points`, `sec:nine` | [Integer lists](PolytopeReconstruction/Data.lean) `PolytopeReconstruction.point` and their real casts `PolytopeReconstruction.p` expand the cyclic coordinates. In `PolytopeReconstruction.common_vertices`, coincidence across lists is equivalent to equal labels below 6, even when comparing arbitrary pairs of labels. [PolytopeReconstruction.inside](PolytopeReconstruction/Interior.lean) uses positive barycentric coordinates near zero. The paper uses the eigenvalues of a three-by-three matrix. The derivation using the weights $(4,2,1)$ and $(1,2,4)$, the perpendicular bisector and the choice $x-y=7$ is on paper. Lean starts from the resulting integer coordinates. |
| `fig:crossings`, `eq:cross` | [Crossings.lean](PolytopeReconstruction/Crossings.lean) proves `PolytopeReconstruction.fixed_six`, `PolytopeReconstruction.crossings`, `PolytopeReconstruction.quadrilateral_face` and `PolytopeReconstruction.diagonal_changes` for all three indices. The positive coefficients give internal intersections. The schematic drawing itself is illustrative. |
| `par:edges` | [PolytopeReconstruction.expose_allowed](PolytopeReconstruction/Edges.lean) checks 78 integer normal vectors for singletons and edges across the two hulls. [PolytopeReconstruction.only_allowed](PolytopeReconstruction/Diagonals.lean) excludes the six diagonals in each. The paper counts 15 edges on the six common vertices, 12 between these and the three moving vertices, and three among the moving vertices. Lean checks the edge set separately from the classification of facets. |
| `par:edges`, `eq:values` | [Values.lean](PolytopeReconstruction/Values.lean) defines `PolytopeReconstruction.CrossingValues` using (1) before division. [PolytopeReconstruction.crossing_values_iff](PolytopeReconstruction/Interpolation.lean) constructs the affine function by solving on the common simplex. The paper shows that the space of affine value vectors and the solution space of the three crossing equations both have dimension six. |
| Lemma 1, `lem:facets`, `par:paths` | [Facets.lean](PolytopeReconstruction/Facets.lean) defines `PolytopeReconstruction.facetSupport` and `PolytopeReconstruction.facetWeight`. Columns 0, 1, 2 use the nine paths of the lemma with values multiplied by 440. Column 3 uses the three exceptional supports with values multiplied by 44, including $M$ and one additional label. It is not a path with three intermediate vertices. `PolytopeReconstruction.facet_weight_spec` verifies the crossing equations, nonnegativity and the precise supports. `PolytopeReconstruction.facet_antichain` proves distinctness and minimality within the list. |
| Lemma 1, exhaustiveness | In [FacetsClassification.lean](PolytopeReconstruction/FacetsClassification.lean) `PolytopeReconstruction.contains_facet_support` uses positivity propagation across the three crossings. Summing them forces some positive $B_j$ in $P$ or $A_j$ in $Q$. The kernel checks all 512 patterns of positivity for each list against these conditions. The paper follows a path until the first positive $B_j$ or uses the sign of $1-\lambda^3$. |
| Lemma 1, from labels to facets | `PolytopeReconstruction.face_support_iff` characterizes arbitrary face label sets. `PolytopeReconstruction.FacetLabels` means maximal among proper face label sets. `PolytopeReconstruction.facet_labels_iff` and `PolytopeReconstruction.facet_count` classify and count them. `PolytopeReconstruction.common_facets_iff` and `PolytopeReconstruction.common_facet_count` find exactly nine sets of labels common to both lists. The points occupying those labels may differ. |
| Lemma 1, Euclidean polytopes | `PolytopeReconstruction.FacetOf` uses maximality among all proper exposed subsets. `PolytopeReconstruction.euclidean_facet_iff` quantifies over arbitrary subsets of Euclidean five-space and identifies precisely the convex hulls on the twelve complements. `PolytopeReconstruction.euclidean_facet_count` proves their number is twelve for each polytope. |
| Additional verification of edges | [PolytopeReconstruction.path_cover](PolytopeReconstruction/Paths.lean) also checks the longer paths with three intermediate vertices and sums the paths avoiding a prescribed singleton or pair. `PolytopeReconstruction.ExposesPair` specifies the exact zeros. [PolytopeReconstruction.path_edge](PolytopeReconstruction/PathFaces.lean) produces a supporting functional. The quadrilaterals use the separate normals in Crossings.lean. |
| `par:triangle` | [PolytopeReconstruction.lost_triangle](PolytopeReconstruction/LostTriangle.lean) uses $(1,1,1,0,0)$ and the barycentre identity $11\bar a=10\bar b+\bar m$ in $Q$. [PolytopeReconstruction.nine_triangle](PolytopeReconstruction/Relabelling.lean) gives the exposed-face equivalence in Euclidean space. Theorem 1 also uses the edge equivalence in `SameData` for each distinct pair of labels below 3. `PolytopeReconstruction.nine_b_triangle` proves the converse behaviour for the triangle with labels 3, 4, 5 in Euclidean space. The interpretation as a local bistellar flip on the six common labels is on paper. Lean proves the two lists of facets and the status of both triangles. |
| `par:triangle`, `eq:cross` | `PolytopeReconstruction.cycle_cube_lt_one` multiplies the three inequalities for arbitrary positive real inputs. `PolytopeReconstruction.triangle_crossing_iff` also constructs the values for $P$. For either list `q`, `PolytopeReconstruction.triangle_via_cycle` with `PolytopeReconstruction.vertices_nine q` proves equivalence between exposure of the triangular hull and $\lambda^3<1$ in the coordinate space. |
| `par:lengths`, `par:midpoints` | [Metric.lean](PolytopeReconstruction/Metric.lean) proves `PolytopeReconstruction.sq_eq`, `PolytopeReconstruction.sq_sub_eq`, `PolytopeReconstruction.sum_values` and `PolytopeReconstruction.not_congruent`. The paper uses a reflection of the first triple to explain the equalities. Lean verifies the products on the coordinates directly. For nonisometry, the sum of **all** squared distances from $a_0$ is $3939$, absent in $Q$. [PolytopeReconstruction.nine_vertex_counterexample](PolytopeReconstruction/NineVertices.lean) collects the finite assertions. |
| `par:midpoints`, uniqueness from edge lengths | [PolytopeReconstruction.edge_lengths_force_identity](PolytopeReconstruction/Relabelling.lean) uses a different sum, restricted to **incident edges**. The nine sums are distinct and agree between the two lists. A graph isomorphism preserving edge lengths must be the identity on the common index set. No radius assumption enters. |
| `par:midpoints`, geometric argument | [PolytopeReconstruction.fixed_pairs_of_scalene_midpoints](PolytopeReconstruction/Midpoints.lean) handles an affine isometry permuting three unordered pairs in a real inner product space. Distinct opposite lengths force all midpoints to be fixed. Swapping a pair would force its difference vector to be perpendicular to the opposite side. The projection formula gives the inner product $4\lVert z_{i+1}-z_{i-1}\rVert^2>0$. Extracting the pairs from the graph, extending the clique correspondence to the ambient space and checking these hypotheses for the family are on paper. |
| `par:midpoints`, arbitrary isometry | [Isometry.lean](PolytopeReconstruction/Isometry.lean) proves `PolytopeReconstruction.isometry_extreme`, `PolytopeReconstruction.isometry_induces_permutation` and `PolytopeReconstruction.nine_no_isometry`. The proof transports open segments by distances. The paper uses midpoints. |
| Abstract and `par:labels`, linear equivalence | In [Relabelling.lean](PolytopeReconstruction/Relabelling.lean), `PolytopeReconstruction.reflection` is a real linear equivalence on the coordinate space `Vec`. Here the planar map is $S(u,v)=(u-v/2,-v)$. The proofs `PolytopeReconstruction.reflect_involutive`, `PolytopeReconstruction.reflect_points` and `PolytopeReconstruction.reflect_hull` verify the formula, its effect on the nine points via `PolytopeReconstruction.reverseLabels` and equality of the image hull with the second hull. `PolytopeReconstruction.nine_linear_equiv` conjugates the map by `PolytopeReconstruction.euclid` and proves the image equality in Euclidean space. The proof of `PolytopeReconstruction.nine_same_type` transports the face orders using `PolytopeReconstruction.image_hull`. |
| `par:labels`, §1.1 and Theorem 4.7 | For the explicit triangle one also has a check using radii alone. The linear map sends $a_0$ to $b_0$ (labels 0 and 3). The squared radii $106$ and $98$ occur in `PolytopeReconstruction.radius_values`. By `PolytopeReconstruction.radii_force_identity` the identity is the only radius-preserving permutation, and `PolytopeReconstruction.nine_triangle` separates the faces under that labelling. The application to Winter's common correspondence is explained on paper. |

### Ten vertices

| Label | Evidence and proof differences |
|---|---|
| `eq:s`, `sec:ten` | [TenData.lean](PolytopeReconstruction/TenData.lean) appends $(0,0,0,1,-1)$ in `PolytopeReconstruction.point10` and `PolytopeReconstruction.p10`. `PolytopeReconstruction.p10_castSucc` identifies the first nine entries. [TenVertices.lean](PolytopeReconstruction/TenVertices.lean) proves `PolytopeReconstruction.p10_injective`, `PolytopeReconstruction.inside10` by inclusion, `PolytopeReconstruction.sq10_eq` and `PolytopeReconstruction.sq10_sub_eq`. For any affine functional on the explicit coordinates, `PolytopeReconstruction.value_at_s` identifies its value at label 9 with `PolytopeReconstruction.valueAtS` from (4). The formula in terms of the midpoints is given on paper. |
| `par:extend`, `eq:forms` | [PolytopeReconstruction.exposed10_iff](PolytopeReconstruction/TenEdges.lean) checks 98 singleton and edge normals across the two hulls and restricts a hypothetical exposed diagonal to the old list. The paper uses three surviving facets for the old edges and two visible facets with disjoint complements for the new edges. |
| `eq:forms`, signs | In [ExactMarks.lean](PolytopeReconstruction/ExactMarks.lean) `PolytopeReconstruction.negativeRow` specifies the unique negative value in each of the four columns. `PolytopeReconstruction.facet_sign` proves that these values are strictly negative and the eight others strictly positive. Together with Lemma 1 and the affine formula for $s$ this identifies the four visible facets by their complements. The paper compares endpoint ratios. |
| `par:extend`, preserving zeros | [Correction.lean](PolytopeReconstruction/Correction.lean) proves `PolytopeReconstruction.raise_at_s` and `PolytopeReconstruction.zero_at_s` by adding a nonnegative multiple of a correction. The auxiliary witnesses in [Paths.lean](PolytopeReconstruction/Paths.lean) are `PolytopeReconstruction.positive_path`, `PolytopeReconstruction.negative_path` and `PolytopeReconstruction.negative_path_pair`, using `PolytopeReconstruction.AvoidsPair`. In [PathFaces.lean](PolytopeReconstruction/PathFaces.lean), `PolytopeReconstruction.path_old_edge` and `PolytopeReconstruction.path_new_edge` turn these values into supporting functionals. |
| `par:missing`, `fig:missing` | `PolytopeReconstruction.triangle10` requires three distinct labels and exactly those maximizers. [MissingTriangles.lean](PolytopeReconstruction/MissingTriangles.lean) defines `PolytopeReconstruction.missing10`. For $P^+$, 26 normals leave only the four pairs in $\{1,5\}\times\{4,6\}$ up to order. `PolytopeReconstruction.at_most_two_missing` says that among three marked neighbours two must coincide. For $Q^+$, `PolytopeReconstruction.three_missing` certifies the marks from label 1 to 4, 6 and 2 by linear contradictions in the coordinates. The main proof needs only these bounds. The exact lists in Figure 2 are proved separately below. |
| `par:missing`, second proof | In $P^+$, `PolytopeReconstruction.path_triangle` exposes the triangle for any old edge outside `PolytopeReconstruction.possibleMark`. In $Q^+$, `PolytopeReconstruction.three_positive` forces the three strict inequalities simultaneously. `PolytopeReconstruction.path_obstruction` applies this to exclude the three proposed faces. This gives the same sufficient bounds without the table of supporting normals. |
| `par:missing`, visibility criterion | [PolytopeReconstruction.missing10_iff_hidden](PolytopeReconstruction/ExactMarks.lean) tests all twelve defining functions on the facets containing the old pair. `PolytopeReconstruction.marked_iff_hits` gives the equivalent test of meeting all four complements. For marks, Lean rules out an exposing function by linear arithmetic, using strict positivity at $b_0$. For every unmarked old edge, the function of a visible facet permits a correction to zero at $s$. The argument in the paper about a segment entering the interior is not formalized. |
| Figure 2, `fig:missing` | For arbitrary old labels in either order, `PolytopeReconstruction.missing10_iff_marked` identifies the missing triangles through $s$ with `PolytopeReconstruction.markedEdges`. `PolytopeReconstruction.euclidean_mark_iff` states the equivalence directly for the three Euclidean segments and the triangular hull. The increasing pairs are $(1,4),(1,6),(5,6)$ and either $(4,5)$ in $P^+$ or $(1,2)$ in $Q^+$. `PolytopeReconstruction.marked_edges_ordered`, `PolytopeReconstruction.marked_edges_exact`, `PolytopeReconstruction.four_marks` and `PolytopeReconstruction.maximum_mark_degree` prove the ordered list, cardinality four on each side and maximum degrees two and three. The descriptions as a cycle and a tree ignore isolated vertices and are immediate from the lists. |
| `par:missing`, `thm:ten` | `PolytopeReconstruction.no_matching_faces` fixes the unique universal label 9 and pulls the three marks back through an arbitrary permutation preserving exposed pairs and triples in both directions. [PolytopeReconstruction.ten_vertex_counterexample](PolytopeReconstruction/TenVertices.lean) collects this finite obstruction and the data. [TenFaces.lean](PolytopeReconstruction/TenFaces.lean) proves `PolytopeReconstruction.vertices_ten` and `PolytopeReconstruction.ten_no_order_iso` by applying the face-order results above. |

### Remarks and extensions

| Winter | Label | Scope |
|---|---|---|
| Conjectures 1.2 and 5.1 (§5.2, idea credited by Winter to Joseph Doolittle) | `rem:inequalities` | **Inputs formalized** in `PolytopeReconstruction.nine_vertex_theorem`. In the paper $P',Q'$ distinguish the general statement of 1.2 from the example $P,Q$. The graph isomorphism pairs the vertices. The metric inequalities are separate assumptions. In IMRN 5.1, the graph of $P'\subset\mathbb R^d$ is embedded in $\mathbb R^e$. The counterexample takes $d=e=5$. Both comparisons hold at equality, and zero is interior. The paper applies these facts to the graph placement and uses the incident edge directions to show each translated cone contains a neighbourhood of zero. No cone assertion is formalized. |
| §1.1, Theorem 4.7, Corollary 4.10 and Question 5.12 | `rem:finite` | **Paper**. Each labelled face lattice fixes the dimension. The same correspondence must identify faces and measurements. Counting the finitely many possible labelled lattices gives finitely many shapes up to orthogonal transformations. The remark assumes an interior origin. Question 5.12 also considers other positions of the origin. |
| Conjecture 1.1 and Question 5.7 above dimension five | `rem:pyramids` | **Paper**. Check sections and distances at each step. Intersecting the facets omitting one vertex recovers the original base, so any proposed isometry or order isomorphism restricts to the base. |

## Statement review

AI agents using GPT-6.3 Astra Max (OpenAI) and Claude Opus 5.6 (Anthropic) developed the examples, proofs and formalization. Separate AI reviewers compared the formal statements with the paper. The [authorship statement](README.md#authorship-and-ai-use) describes the scope of the author’s verification.

The following distinctions matter when comparing the article with the formal statements. The summary in `sec:verification` refers to the integer example throughout.

- **Theorem 1.** Each injective list exhausts the extreme points of its hull. Thus the permutations of the nine labels account for every vertex bijection. The uniqueness clause assumes preservation of adjacency and edge lengths. It does not assume preservation of radii or faces.
- **Theorem 2.** An arbitrary isomorphism of the two face lattices is excluded, even if it changes all the vertex labels and ignores the measurements.
- **Lemma 1.** Each hull has twelve geometric facets. Nine sets of labels occur as facets in both lists. The points occupying those labels may differ.
- **Figure 2.** The equivalence for a marked edge tests a pair of distinct old vertices in either order. The three sides must be exposed segments and the triangular hull must fail to be a face. The list and the count use $i<j$ to record each marked edge once.

### Lean checks

The 31 library modules compile from fresh project objects with the pinned dependencies. Challenge is a separate, thirty-second module. This guide covers all 24 manuscript labels. Across the 120 declarations named here, including both main theorems and both finite certificates, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the integer witnesses in the sources. These checks do not establish that the formal statements faithfully express the paper's claims.

### Exact calculations outside Lean

Run `python3.12 check.py` from the package root. The [calculation](check.py) uses the standard library only. It checks the three perpendicular bisectors, the path supports and the signs of the twelve facet functions at $s$. It also computes supporting hyperplanes from minors. Of the 48 graph isomorphisms at nine vertices, one preserves lengths, three preserve faces and none preserve both. At ten vertices it finds 22 facets on each side, maximum facet incidences 15 and 14, and four marks on each side with maximum degrees 2 and 3. Intersecting the new facets gives the same marks as the visibility criterion. The 48 permutations and the facet incidences at ten vertices are separate calculations outside Lean.

### Compared versions

The SHA-256 digests identify the separate manuscript and the exact code compared with it. The PDF digest identifies one rendering. Different TeX installations may produce different PDF bytes. The library digest includes its 31 sources, toolchain, Lake configuration and dependency manifest. The independent statement and its configuration are listed separately.

```text
2c451c526a922e790f8dc7b8316dbd7c7951df284d2bcfdb09a5af04a3e6a698  reconstruction.tex
9f2416db14a3b6b5dd644823ba5456f5bcbd202847b299128cfcd045961b953d  reconstruction.pdf
24d02f6e82ee02e1a4c5adf08a09ad22fc3a90bae06e7de01ad1781a1d2eed61  lake-manifest.json
5a4490b16f339119ad28575215eda6c81122e131ab54a454ddbfdea289d44980  Lean library build inputs
33f7f5c6e724188db66e2d44b1286e79a3d1f1136ba2a7b018d56fcf3ef21f1f  Challenge.lean
a44f35d46c1a3923c19177f38580136699957329787c8eb6af18d5fe2352893b  comparator.json
```

To reproduce the aggregate digest from this directory, hash the checksum listing including the relative paths.

```sh
export LC_ALL=C
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json \
  PolytopeReconstruction.lean PolytopeReconstruction/*.lean | shasum -a 256
```
