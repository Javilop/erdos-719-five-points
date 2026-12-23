# Matching payments in links

[Article in this repository](../paper.pdf) · [Lean source](LinkGeometry.lean)

This supplement proves reduction and expansion results shared by three arguments on four-sets. The proofs use finite sets over an arbitrary ambient type. The formalization does not certify the complete articles or their separate enumerations.

## From rows to graph links

A rank-k packing consists of k-sets with no common face of size k−1 between distinct members. A weak reduction selects a nonempty packing M and at most (k−1)|M| faces covering every other row that shares a face with M. A closed reduction covers M as well. In a graph, a weak reduction is a nonempty matching and at most as many vertices covering all unselected edges incident to its ends. The namespace is LinkReduction.

| Declaration | Inputs and proved conclusion |
|---|---|
| lift, pairLink | A weak reduction in the actual link gives a closed reduction upstairs. The pair-link argument iterates the construction. |
| strictExpansion | In a graph with no weak reduction, every nonempty independent set I of active vertices has more neighbours than members. |
| tightEscape, tightTwo | If I has just one more neighbour than member and y sees just one member, y must have a neighbour outside I and its neighbourhood. In particular, when I and its neighbours exhaust the graph, every vertex outside I sees at least two members. |
| starLists | From a triple family T with no weak reduction, any point transversal X and any centre outside X, construct the exterior slots and the colours in its link. Every nonempty slot subcollection has more colours than slots. On a nonempty tight star each colour occurs in at least two slots. |
| Minimal.noClosed, Minimal.strict | Starting with a smallest full counterexample on four-sets containing no three pairwise disjoint members, deleting paid rows preserves fullness. A closed reduction would splice with the bound on a smaller family, and strict expansion follows in each pair graph. |
| fenced, deletionBound | Combine a matching away from the closed neighbourhood of I with one matching all of I. This proves the deletion inequality from the finite data described below. |

The lift buys the old packed rows as opposite faces and adjoins the link point to the old payments. For strict expansion take a smallest violating independent set, apply Hall's theorem and pay the neighbourhood. In the tight case reserve y for its unique neighbour and pay the remaining neighbours. These proofs build the matching and its payment from the edges, without assuming the expansion inequalities as inputs.

## Where the formal results apply

* [Five points, §2](https://github.com/Javilop/erdos-719-five-points/blob/09bb601b8e7363afd62d5fd93546706fcd8ee24c/paper.tex). In starLists take the active points of the link graph within X as B and all its other active points as the slots. The test works for any finite X. A five-point transversal gives at most four slots from the strict inequality.
* [Disjoint tetrahedra, §2](https://github.com/Javilop/erdos-719-disjoint-tetrahedra/blob/68a10a7f77435b9e3a43169cbddffa8b822d7008/paper.tex). A full family contains every four-set whose four faces belong to its shadow. The formal minimality hypothesis states failure of the packing-covering bound together with its validity on every smaller full subfamily with the same disjointness restriction. No existence of a counterexample is asserted.
* [Tight families, §§21, 22 and 28](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.tex). Section 21 excludes weak reductions in triple links in its own minimality setting. A weak reduction in a pair graph would give one there by lift and weaken. The graph results then apply. The tight-family hypothesis from Section 21 is distinct from the minimality assumption in Minimal.noClosed.

## An alternative deduction of the tree count in Section 28

Delete a nonempty set Z from an active graph with no weak reduction. In each of the c remaining trees without a perfect matching, take an independent set with strictly fewer neighbours inside the tree. Such a set exists by Hall’s theorem applied to the two parts of the tree, taking the larger part if unbalanced. Unite the chosen sets into I. The number of neighbours of I outside Z is at most |I|−c.

In the other b trees let R be the union of perfect matchings. The unmatched edges incident with R outside Z number exactly |R|−b, by the edge count in a tree. The endpoints of R avoid I and all its neighbours.

The following step is formalized in deletionBound. Match all of I at once into its neighbourhood in the original graph, using strict expansion. Combine this matching with R. Buy Z, the remaining neighbours of I, and one endpoint of each of the at most |R|−b other edges. These vertices cover all unselected edges incident to the matching. If b+c ≥ |Z| this gives a nonempty reduction, which is impossible. Thus b+c < |Z|.

The formal inputs are the graph, Z, I, R and a list of unmatched residual edges with the separation, incidence and two count bounds above. The decomposition into trees, the bipartite observation producing I and the elementary tree edge count are written arguments. Since each nontree component has at least its order in edges, a graph of order q retains at least q−2|Z|+1 edges after deletion.

## Reproduction

Use Lean 4.36.0, the pinned Mathlib version and Python 3.10 or later. Run inside this directory.

    export LEAN_NUM_THREADS=1
    lake exe cache get Mathlib.Data.Finset.Card Mathlib.Combinatorics.Hall.Finite
    lake build
    bash ci/check.sh

The script runs the independent path and graph controls, checks the axiom reports of all 16 public theorems, reruns the original source, requires seven edited statements to fail at their proofs, and performs a fresh kernel replay. A rejected edit shows that the original proof fails for that alteration. The explicit examples test critical hypotheses separately.

* [link_controls.py](link_controls.py) lifts a path twice with contacts outside both stars and tests the loss of either payment at each stage.
* [graph_checks.py](graph_checks.py) enumerates possible weak reductions in small graphs and tests strict expansion consequences, a mixed deletion and the omission of separation or irreducibility.

The code in this directory is distributed under [Apache 2.0](LICENSE-APACHE). The build uses [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). The article’s authorship and assistance statement applies to this supplement.
