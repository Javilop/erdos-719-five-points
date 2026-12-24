# Why the second packing is covered

[The paper](paper.tex#L169-L199) uses **closed** neighbourhoods in Lemma 4. In particular we need to cover the second packing itself. This note gives the details of that step, the conditions tested by the two programs, and some other short arguments used in Theorems 1 and 5.

The extra [Lean file](formal/Payments.lean) treats the local payment argument for two roots. It does not assert that every configuration passes a particular assignment test. The finite searches and the later inequalities serve different purposes. The bound through nine and the deletion result at ten remain mathematical inputs as listed in the [README](README.md#scope-of-the-proofs).

## From two assignments to a closed neighbourhood

Use [the notation of Section 3](paper.tex#L299-L338). The two roots are z and w. For each exterior edge that they see, let x be the colour assigned first and y the colour assigned second. These are functions of the edge. Both assignments are proper, their choices agree at the two ends of the common edge, and x and y differ on **each** edge.

The first packing contains a triple on every incident exterior edge. A further triple at either root would have to avoid all these edges. It would then need two unused active colours at that root. There is only one because the star is tight. Thus extending the first packing as in Lemma 4 does not delete another triple through a root. Every second choice remains. The lemma deletes the packing from the family, leaving other triples that touch the packing in the residue.

In the second round buy the opposite pair on each edge to a non-root. At each root buy the pairs with all its active colours except the one omitted there. Call the omissions i and j. If t counts distinct incident edges and c is the number of common edges, the number of purchases is at most

    (t − c) + (d_z + 1 − 1) + (d_w + 1 − 1) = 2t,

since d_z + d_w = t + c. Repetition only reduces the cost. The first round made two more purchases at most.

| Kind of remaining triple | Why a bought pair lies in it |
| --- | --- |
| Both roots and a colour a | Failure requires i = j = a. On the common list this is allowed only if a was the first choice, which has been deleted. In particular it cannot be the second choice. |
| A root r, a non-root v and a colour a | If r omits a, its first choice on rv is absent from the residue. The alternative payments are the opposite pair va from the second choice on rv or that same pair from the other root's second choice at v. |
| A root and two colours | The colours are distinct. At most one is omitted. |
| Neither root, but touching the second packing | A triple away from the roots can only meet a selected triple in a pair opposite a root on an edge to a non-root. That pair was bought. |

These cases include the selected triples. In a one-root test there is no common edge and no payment from another root. The same count then uses t opposite pairs and t retained active colours.

### What the programs test

A second-round omission at an external slot is possible if its colour is absent from the slot, removed in the first round, bought in the second, or bought by the other root in the second round at the **same** external neighbour. A first choice at the other root is never a payment in the residue.

* [The C++ test](verify.cpp#L179-L225) tries individual omissions. The initial search requires no help from the other root. The [shared-neighbour search](verify.cpp#L264-L275) checks outstanding slots against the other root's second choices. Both tests reject equal omissions on the common list after deleting the first choice.
* [The JavaScript test](five-any.js#L245-L258) keeps the nonempty sets I and J of permitted omissions. Let B be the common list minus the first choice, or the empty set without adjacency. A compatible pair exists exactly if the union of I and J contains at least two elements, or that union misses B. Indeed, if no unequal cross-pair exists, both sets must consist of the same single colour. [The earlier test](five-any.js#L166-L192) uses the same rule with no sharing.

For a concrete failure of the reversed test, take common colours 0 and 1, first choice 0, second choice 1 and forced omission 1 at each end. Removing 1 from the forbidden set would leave the selected triple with colour 1 uncovered.

### What the extra proof verifies

[Payments.lean](formal/Payments.lean) uses predicates on pair labels. It separates the two roots, the external vertices and the colours. A triple through a root is represented by its three pairs. A triple away from the roots is allowed arbitrary incidences subject only to lacking root pairs. This weakening suffices for the last row of the table.

* **mask_iff** proves the equivalence for arbitrary nonempty omission sets. The concrete mask check runs all 31 × 31 × 32 combinations for five colours.
* **packing_remaining** proves disjointness of the second choices from the first choices as sets of triples. The maximality argument above accounts for any extra members of the extension.
* **common_paid** and **packing_paid** handle the common edge and both kinds of selected triple.
* **touches_paid** handles the four rows of the table. **closed_paid** combines the conclusion for selected triples and for surviving triples meeting them.

Run `bash ci/formal.sh` with Lean 4.33.1 and Python 3.10 or later. [The added checks](ci/payments.py) compare six axiom reports, replay from an empty kernel and reject four altered conditions. They do not prove the correctness of the C++ or JavaScript code. To rerun both complete finite checks, use `python3 -B verify.py`.

## Other steps in Theorem 1

* **Strict expansion** ([Section 2](paper.tex#L218-L239)). The active link has no isolated vertices. Let I be a smallest nonempty independent set with at most as many neighbours as vertices. To match its neighbourhood into I, consider any subset Y of the neighbourhood with fewer than |Y| neighbours in I. Deleting those neighbours leaves a nonempty independent set with at most |N(I)| − |Y| neighbours. It is smaller, since a nonempty Y has a neighbour in I. This contradicts minimality. Hall therefore gives the matching, and N(I) pays for it. See [strictExpansion and starLists](formal-links/LinkGeometry.lean).
* **Two link matchings** ([Section 2](paper.tex#L256-L270)). In the first step, buying the opposite edges of M covers its lifted triples. The vertex cover of the link minus M pays for every other triple through z. A contact away from z uses a bought opposite edge. Maximality leaves exactly the matching edges removed at z. In the second step the opposite edges of N again pay for its own lifted triples.
* **Witness uniqueness** ([Section 3](paper.tex#L340-L350)). The two intersecting two-element lists have union of size three. Each remaining slot contains both missing colours. Any further two-element list is thus the complementary pair, disjoint from the original two. The last two lists cannot both be that pair, by strict expansion.
* **Charging** ([Section 4](paper.tex#L482-L509)). Different slots at a fixed end have distinct classes in the proper edge colouring and hence distinct assigned names. A saved colour of the original edge can be charged once at each end, which accounts for the factor one half. Other edges at opposite ends are different because the graph is simple. No independence across ends is needed.
* **Final sum** ([Section 5](paper.tex#L559-L624)). The implications for pairs of stars in this step refer to the four items starting at [line 352](paper.tex#L352), as distinct from the single-star tests at [line 272](paper.tex#L272). The program checks strict positivity after clearing denominators. Its displayed integer margin rounds down.

## Three details in the written argument of Theorem 5

1. [The link table](paper.tex#L740-L781) omits (s,u,h) = (1,1,3). Such a link has 2s + u + h = 6 vertices. The extra exterior vertex has neighbours only among the three centres. This contradicts the minimum degree four at order six. The later use of the bound on three-element lists in the case (2,1,4) needs only the already established rows with h = 3.
2. [The remaining high rows](paper.tex#L1089-L1122) may touch a high row previously treated at a triple contact. Its remaining side was converted to a terminal edge. The new contact is with a low chain, so it contributes no edge between two remaining high rows. Each remaining high row has at least one such low contact or another contact with a low chain, as there are no critical rows left.
3. [The last expectation](paper.tex#L1352-L1375) needs a gain of at least one half when the three list sizes sum to six. Two intersecting distinct lists of size two already give union probability 1/3 + 1/3 − 1/8 = 13/24. For disjoint lists the intersection event is impossible. The third event can only increase the probability.

This supplement was prepared for Javi Lopez using OpenAI Codex (GPT-6), with a separate written analysis by Claude. It records AI-assisted mathematical work. No independent human review is claimed.
