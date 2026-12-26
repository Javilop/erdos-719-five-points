# Five points: checking the written core of Theorem 1 (Sections 2–5) and Theorem 5 (Section 6)

Repository `Javilop/erdos-719-five-points`. Reviewed commit `09bb601b8e7363afd62d5fd93546706fcd8ee24c` (20 Dec, run 50567040484). Guide baseline `00ea18a421f8bf895b5bc0346ab63b72fb17a24a` (24 Dec, run 51615962336, green). Between the two:

- `1feddd4` (23 Dec) adds `formal-links/LinkGeometry.lean`: a Lean 4.36 proof, with Mathlib, of the link lemmas shared with fzpt5t and 4zz7qr (run 51210038590, green).
- `00ea18a` (24 Dec) adds `CHECKING.md`, `formal/Payments.lean` and `ci/payments.py`. These prove that the two-assignment test of §3 covers the closed neighbourhood of the second packing.

`paper.tex`, `verify.cpp`, `five-any.js` and `certificate.txt` are **unchanged** since `09bb601`. EPAD row [6tb3g3](https://erdosproblemaday.com/submission/6tb3g3). The original guide used the page as fetched on 25 December.

**Reproducibility supplement.** In its 26 December update EPAD reported rebuilding the Lean files and left the guide's independent two-root enumeration unrerun. The nonadjacent part can now be checked with `python3 -I -B ci/nonadjacent.py --stars`. See [the replay and count reconciliation](NONADJACENT.md). The dependencies at nine and ten remain separate inputs.

**The 20 December review (UNVERIFIED).** It reran the finite part of Theorem 1 with its own controls and checked Corollaries 2–3 given Theorem 1. It lists as not checked:

> "Sections 2–5: that the enumeration and certificate cover every case of Theorem 1."
> "Theorem 5 (Section 6, about 730 lines)."

It adds that both rest on "the bound through nine (xhqdnr, 6929656, PARTIAL) and the deletion result at ten (u3qaa6, d1c9aca, PARTIAL)".

This guide checks both items at the guide baseline. Line numbers refer to `paper.tex` (identical at `09bb601` and `00ea18a`).

**Summary of what we found:**
- **Theorem 1, Sections 2–5: no false step and no missing case.**
  - The reduction takes an arbitrary family with a five-point transversal down to exactly the objects the programs enumerate (coverage argument in §4 below).
  - The table in §3 has 21 steps. Five places are terse (T1-a, T1-b, T1-c, T1-e, T1-f); each needs at most one sentence, and CHECKING.md (24 Dec) now supplies all five. One wording fix (F2) remains.
  - Two of the written steps are now Lean theorems. The strict-expansion and tight-star facts of §2 are `starLists` and `strictExpansion` (LinkGeometry). The closed-neighbourhood payment of §3 is `closed_paid` (Payments). We matched both statements and rebuilt them locally.
- **Theorem 5, Section 6: no false step.** Lemmas 6–10 are proved and used within their hypotheses. Four places are terse (T5-a, T5-d, T5-e, F4). CHECKING.md now covers three of them.
- **The two-root enumeration, now fully rerun by our own code.**
  - Nonadjacent roots: (3,3), (3,4) and, new on 25 December, all 13,983,000 pairs of degree (4,4). Our totals, 14,820,060 pairs and 16,128 fallback failures, equal the C++ program's "nonadjacent pairs" and "exceptions" exactly.
  - Adjacent roots: every degree class, including 2,809,208 pairs of degree (4,4).
  - 0 violations of items 1, 3 or 4.
- **Inputs.** Both theorems use [nine, Thm 1] (τ ≤ 2ν for ν ≤ 9) and [ten, Thm 1] (the ν = 10 deletion result) as black boxes. The quantifiers match at every call site. These inputs are PARTIAL at EPAD (xhqdnr, u3qaa6), so both theorems are conditional on them.
- **No real error found.**

**What is still outside Lean:** the enumeration and the certificate (computer-checked by two programs and by our own code), the written core of Theorem 5, and the inputs [nine] and [ten].

## 1. The claims

**Setting (L63–70).** For a family of k-sets, a face has size k − 1. Two members touch if they share a face; ν and τ are the maximum packing and the minimum face cover. A point transversal is a set of points meeting every member.

**Theorem 1 (L92–96).** Let T be a nonempty family of triples with a point transversal of size at most five. There is a nonempty packing M in T such that at most 2|M| pairs cover all triples of T ∖ M touching M.

**Corollaries 2–3 (L102–135).** These give τ ≤ 3ν for four-sets, and τ ≤ (k−1)ν for k-sets (k ≥ 4), when five points meet every member. EPAD checked them.

**Theorem 5 (L660–667).** Let F be the family of all tetrahedra of a 3-graph. Suppose some set X of at most four points leaves a packing: no two tetrahedra disjoint from X share a triple. Then τ(F) ≤ 3ν(F).

## 2. What Lean covers (00ea18a), and our rebuild

| Lean theorem | File | Paper | Statement check |
|---|---|---|---|
| `twoSuccessive` | formal/Two.lean | Lemma 4 (L185–199) | EPAD checked this file on 20 Dec. Unchanged. |
| `leftoverResidue`, `byResidues`, `liftProjection` | formal/Two.lean | Corollary 2 induction and projection | Same |
| `closed_paid` (with `packing_paid`, `touches_paid`, `common_paid`) | formal/Payments.lean | §3 "Two assignments" (L328–338) and the closed neighbourhood of Lemma 4(2) | `Plan` holds the data: active colours at both roots, slots, the first and second choice on every edge, the common edge's two choices, and one omission per root. `Pass` holds the test conditions: change of colour on every edge, equal omissions on the common list only at the first choice, and the external test (the omission is the first or second choice here, or the other root's second choice at the same vertex). `Legal` lists every triple at the roots: common, outer, two-colour, plus an arbitrary triple avoiding the roots. A triple through a root with two exterior points cannot meet X, so the list is complete. **Conclusion:** every selected triple of the second packing, and every remaining legal triple touching it, contains a bought pair. **Exactly the closed-neighbourhood claim that Lemma 4(2) needs.** |
| `packing_remaining` | formal/Payments.lean | §3 | The second choices differ from the first choices as triples. |
| `mask_iff` | formal/Payments.lean | the JavaScript omission rule (CHECKING.md) | The set-level criterion: a compatible pair of omissions exists iff the union of the permitted sets has two elements or misses the forbidden set. `ci/payments.py` also checks all 30,752 masks for five colours. |
| `starLists` | formal-links/LinkGeometry.lean | §2 "Lists on a graph" (L218–238) | Hypotheses: T is a family of triples, `¬ Reduction false 3 T` (no weak reduction, which is exactly the failure of Theorem 1's conclusion), every triple meets X, and z ∉ X. Conclusions in the link G at z: (1) every nonempty set J of slots has more colours than members; (2) d < b; (3) if b = d + 1, every colour of B lies in at least two slots. **These are the strict-union inequality, d < b ≤ 5 and the tightness fact a_i ≥ 2.** |
| `strictExpansion`, `tightTwo` | formal-links/LinkGeometry.lean | §2 (L218–227); Lemma 6 parts 1–2 (L709–713) | In a graph with no reduction: every nonempty active independent set I has \|N(I)\| > \|I\|. If N(I) ⊆ B with \|B\| = \|I\| + 1, every y ∈ B with N(y) ⊆ I ∪ B sees two members of I. This generalises "every point of the complement sees at least two members". `Reduction false 2` is the paper's graph reduction (nonempty matching, at most \|J\| paid vertices). |

What `closed_paid` does not cover, all written (CHECKING.md, "From two assignments"):
- the count of at most 2t purchases;
- that extending the first packing to a maximum packing removes no other triple through a root;
- that the C++ and JavaScript tests implement `Pass`. CHECKING.md points to the lines; we read them, see §4.

**Local rebuild (25 Dec).** No downloads; `SHA256SUMS` all OK.
- **Two.lean and Payments.lean**, with Lean 4.33.1 (819816b) from a local cache.
  - Two: the 4 axiom reports equal `expected.txt` (`leftoverResidue` uses no axioms). Fresh replay passed. 3 altered statements rejected.
  - Payments: 30,752 masks (80 infeasible). The 6 axiom reports equal `payments-expected.txt` (`packing_remaining` uses only `propext`). Fresh replay passed. 4 altered conditions rejected.
- **LinkGeometry**, with Lean 4.36.0 (611c117) and Mathlib fc4f59e from a local cache.
  - The module built with `-DwarningAsError=true`.
  - `link_controls.py` and `graph_checks.py` passed.
  - 16 axiom reports, all `[propext, Classical.choice, Quot.sound]`. The unmodified source passed and 7 altered statements were rejected.
  - `leanchecker --fresh LinkGeometry` passed.
- **Trust grep:** no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`. The only hit for "axiom" is a comment in Two.lean L8 ("not a new axiom").

## 3. Theorem 1, Sections 2–5, step by step

| # | Lines | Step | Verdict |
|---|---|---|---|
| 1 | 170–177 | Normal form: τ(T ∖ P) ≥ 2p + 1 for every maximum P, and p ≥ 11 | Right, given [nine] (p ≤ 9) and [ten] (p = 10). A failed reduction gives the bound for **every** maximum P, which is what [ten]'s "some maximum packing" needs. |
| 2 | 185–199 | Lemma 4: two successive packings | Right; = Lean `twoSuccessive`. Part 1 uses m ≥ p − 10 (residue packs ≤ 9), part 2 uses j ≥ p − 9. Only [nine] is used, on subfamilies of T. |
| 3 | 201–210 | Exterior graph D and 2p − e ≤ 9 | Right |
| 4 | 212–227 | Star link G; forbidden matching payment; strict expansion via Hall | Right; = Lean `starLists`, `strictExpansion`. *Terse (T1-a):* the Hall condition comes from minimality of the violating set; CHECKING.md now says so. |
| 5 | 229–238 | d < b ≤ 5; tight ⇒ union = B and every a_i ≥ 2 | Right; = `starLists` (2), (3) |
| 6 | 255–270 | The additional test ⇒ p ≥ 10 + k (Lemma 4) | Right. *Terse (T1-b):* the step-1 payment covers every triple through z, and the pairs of N cover the lifted N; CHECKING.md now says so. |
| 7 | 272–297 | Single-star outputs 1–4 (finite) | Rerun by our code: 0 failures (§5) |
| 8 | 299–317 | Two-root packing and the payment 2t + h₀; maximality at the roots | Right |
| 9 | 319–326 | Omission rule ⇒ reduction | Right. *Note (T1-d):* "two roots may not omit the same colour in their common list" is stronger than needed and therefore harmless. |
| 10 | 328–338 | Two assignments ⇒ contradiction with p ≤ 9 + t | Right; = Lean `closed_paid` for the coverage. *Terse (T1-c):* the second packing itself must be covered; the only triple at risk is the common-edge triple, excluded by "equal omissions allowed only at the first choice". CHECKING.md now spells this out. |
| 11 | 340–350 | Witness: soft, degree four, witnesses at most one pair | Right. *Wording (F2):* "contains the two soft colours" should read "the two colours missing from the two short lists (both soft)". A witness can have 3–5 soft colours (12 of 14 profiles), but the deduction only uses those two. *Terse (T1-e):* CHECKING.md now gives the uniqueness argument. |
| 12 | 352–414 | Items 1–4 and their finite tests | The test design matches the reduction (§4). Rerun by our code in every degree class (§5). |
| 13 | 416–440 | s ≤ 3 (p ≤ 16), s ≤ 5 (p = 17), K₃ bounds; item 4's conclusion impossible | Right |
| 14 | 442–450 | p = 11 with all stars tight ⇒ e ≥ 14 (3u ≤ v against 3u + 4v = 26) | Right |
| 15 | 452–509 | Two-round random packing; availability ≥ (5−ℓ)(6−a−a′)₊/20; E[j \| avail] ≤ D₀; Jensen | Right. *Terse (T1-f):* "each colour charged at most once at each end" holds because the slots at one end lie in distinct Vizing classes; CHECKING.md now says so. |
| 16 | 511–536 | Endpoint split (five:V); W(S); 2E ≥ e + ΣW | Right |
| 17 | 538–549 | Bonus g ∈ {1, ½, 0} and (five:upper) | Right |
| 18 | 559–569 | Case partition (q, t, flag) into 17 rows; 2e ≥ h | Right (all 17 rows present) |
| 19 | 572–597 | Σr ≤ 0, ΣU ≤ 0, ΣJ_j ≤ K_j, Σ(4 − d) ≥ 2 | Right |
| 20 | 599–624 | Local inequalities, exclusions 1–3, summation ⇒ contradiction | Right. 1,660 inequalities recomputed from the text by two of our scripts (§5). The displayed margin 91/100,000 is a floor; the exact minimum is 91.5. |
| 21 | 626–650 | Description of the two programs | Matches the C++ and JavaScript source |

## 4. Coverage: does every case reach the enumeration and the certificate? Yes.

1. **Every star is covered.** Every exterior z of degree d ≥ 1 in D has a link G with no forbidden payment. Hence d ≤ 4 and b ≥ d + 1 (L229–231, `starLists`).
   - For d ≤ 3 the enumeration takes every multiset of lists with strict union, up to S₅: 4 + 18 + 78 = 100 multisets. It crosses each with all 1,024 colour graphs Q. The actual (S, Q) is one of the 102,400 tested graphs, after the colour permutation that canonicalises S, and it survives. So (S, b) is a registered profile.
   - For d = 4 every Hall multiset with all a_i ≥ 2 is registered. That is a superset, because ignoring Q only adds profiles.
2. **Each profile determines everything the certificate uses.** W (through ℓ, a_i, z_i), r, U, J_j and 4 − d are functions of (S, b). The 175 profiles (133 tight of degree 4, 42 of degree ≤ 3) represent every actual star. Every exclusion at a row is backed by a lemma valid in that row's case. The 17 rows are exactly the (q, t, flag) triples the partition produces.
3. **Every two-root type is enumerated.**
   - Adjacent pairs: every tight list system with d ∈ {2, 3, 4} and ℓ ≤ d + 1, with no Q filter, so a superset. Tight stars of degree one do not exist, by output 1.
   - Nonadjacent pairs: the registered soft profiles with d ≥ 3, the second root in every labelling and slot order.
   - Common neighbours: every identification is reached, because the second root is taken in every slot order. Identifying disjoint lists changes neither conflicts nor payments (L392–394).
   - The success criteria in both programs are exactly the written payment rules (`verify.cpp` `twophase` and `more`; `five-any.js` L166–192 and L245–258). These are the conditions of `Pass` in Payments.lean.

## 5. Independent checks run on 25 December 2026

The individual Python scripts named below belong to the historical run. The separate [standalone replay](ci/nonadjacent.py) now reproduces the single-star profile filter and the nonadjacent part of §5.3. It reconstructs both quick-test conventions in memory. The other historical checks remain outside this replay.

**5.1 The repository's own checks (00ea18a).** `verify.py` (read before running), with the local SDK passed in `CXXFLAGS`, took 16 s. Both implementations passed, and all ten damaged certificates were rejected.
- C++ figures: 102,400 graphs, 6,017 retained, 175 profiles; 126 soft singles; 14,820,060 nonadjacent pairs (5,476 fallback, 16,128 exceptions); the adjacent counts of the table at L400–411; 4,232 edge inequalities; 1,660 stars; margin 91/100,000.
- The JavaScript reports the same profile and numeric totals.

**5.2 Single stars and the certificate.**

| Script | Claim | Result |
|---|---|---|
| `star.py`, `single.py` (two separate implementations) | §2.3 enumeration | 4 / 18 / 78 multisets, 102,400 graphs, 6,017 survivors; 292 strict-union multisets at d = 4, of which 133 have all a_i ≥ 2; 175 profiles; 0 failures |
| `items.py` | Outputs 1–4 | Output 1: 0 violations. Output 2: 2,146 cases, k = 4 test always succeeds. Output 3: 5,805 cases, 3,852 resolved by the k = 3 test, the rest by a Q-edge, 0 failures. Output 4: 421 cases, at least 76 good permutations of 120 (60 needed). |
| `item2_soft.py` | Item 2 | All 126 soft profiles (degrees 2/3/4: 1/7/118), 0 failures |
| `cert.py`, `numeric.py` (two separate implementations) | §§4–5 certificate | 4 tables × 54 endpoint types, 17 rows. 4,232 ordered (five:V) checks, minimum slack 0 at key 3313 paired with itself. 1,660 final inequalities, minimum margin 91.5/100,000 per unit degree at row (15, 1, 0). Ranges and the positive bracket hold. |

**5.3 The two-root items, exhaustive.** Same test design as §3 of the paper: first star canonical, second star in every labelling and order, every subset of the aligned slots as common neighbours, and the witness conclusion checked on every failure.

| Class | Pairs | Result |
|---|---|---|
| Nonadjacent (3,3) | 7,560 | 0 failures |
| Nonadjacent (3,4) | 829,500 | 0 failures |
| **Nonadjacent (4,4), new** | **13,983,000** | 13,978,532 resolved by the quick test; 4,468 need the subset search (71,488 subset tests); **16,128 fallback failures, all with ≥ 2 witnesses; 0 violations** |
| Adjacent (2,2), (2,3), (2,4), (3,3), (3,4) | 1 / 50 / 4,591 / 963 / 99,137 | Items 1, 3, 4: 0 failures |
| Adjacent (4,4), two runs (10 and 5 shards) with identical totals | 2,809,208 | Item 1: 1,516,923 tests. Item 3: 2,373,387 tests, 2,016 fallback failures, all with a witness. Item 4: 1,716,162 tests, no fallback failure. 0 violations. |

The nonadjacent totals, 7,560 + 829,500 + 13,983,000 = 14,820,060 pairs and 16,128 failures, equal the C++ program's "nonadjacent pairs" and "exceptions" **exactly**. The C++ quick test also requires different choices at aligned slots with identical two-element lists. These slots cannot be identified. Dropping that constraint resolves 1,008 more pairs immediately. The [breakdown](NONADJACENT.md) accounts for all 8,032 extra C++ subset tests. Of the 16,128 full failures, 16,064 have two witnesses and 64 have three.

**5.4 Independent samplers.** `roots3.py` and `roots4.py` were written separately from both the programs and §5.3, with random labelled pairs and random identifications.
- 78,777 configurations in total;
- items 1, 3 (adjacent and nonadjacent) and 4 all exercised;
- 21 full-test failures, all meeting the witness conclusion;
- 0 violations.

**5.5 Theorem 5, finite pieces.**
- `links4.py`: Lemmas 7–8, exhaustive over graph links on at most 8 vertices. Every claim holds on all irreducible links of types (0,1,4), (0,2,3), (0,2,4), (1,0,3), (1,0,4), (2,0,3), (0,3,4) and (1,1,4) (26 to 10,138 links each), and on (2,0,4) with the list bounds proved at L823–829. The excluded types (0,1,3), (1,1,3), (0,3,3), (1,2,3), (2,1,3) and (1,2,4) have no irreducible link, which confirms the table's exclusions. The types (2,1,4) and (3,0,4) have 9–10 vertices; we checked them by hand only.
- `tri.py`: the minimum union probability at list sizes summing to six is 5/8 ≥ 13/24, and the minimum expected number of coloured sides is 17/8 ≥ 2 (§6.8).
- `tri3.py`: the minimum expectation in the f = 3 replacement is 9/4 ≥ 13/6.

**5.6 Teeth.**
- The repository rejects 10 damaged certificates, 3 altered Two statements, 4 altered Payments conditions and 7 altered LinkGeometry statements.
- Our `numeric.py` rejects two damaged certificates (V 2100 raised to 90000; row C 14 1 0 zeroed).
- In the nonadjacent (4,4) class, 16,128 configurations fail every assignment test. So the witness conclusion is needed and is exercised, not vacuous.

## 6. Theorem 5, Section 6, step by step

| # | Lines | Step | Verdict |
|---|---|---|---|
| 1 | 677–694 | Minimal counterexample; no reduction in any G_ab | Right |
| 2 | 696–707 | (four:point): τ(T ∖ M) ≥ 2p + 1 for every maximum M, p ≥ 11 | Right, given [nine] and [ten] |
| 3 | 709–738 | Lemma 6: expansion, "sees two", minimum degree 2, order ≥ 5, degrees 3 and 4 in orders 5 and 6 | Right; parts 1–2 = Lean `strictExpansion`, `tightTwo` |
| 4 | 740–821 | Lemma 7: the table of (s, u, h) and the claims about Q | Right (`links4.py`). *Terse (T5-a):* the exclusion of (1,1,3) (order 6, so minimum degree 4, but the extra vertex has ≤ 3 neighbours) is not stated; CHECKING.md now states it. |
| 5 | 823–833 | All lists ≥ 2; (four:long) | Right |
| 6 | 835–952 | Lemma 8: \|Q\| ≥ 2, unions ≥ 3, two reservable pairs | Right; each reduction re-derived ("match J, pay ≤ \|J\|") and brute-forced |
| 7 | 954–980 | Choice of v; q ≤ 6, and q ≤ 4 or 3 where needed | Right |
| 8 | 982–991 | Rows; a partial proper list colouring gives a packing | Right |
| 9 | 993–1008 | n₅, n₆; cover saving g ≥ n₅/6 + 2n₆/7 | Right |
| 10 | 1011–1025 | Maximum cut; high rows | Right |
| 11 | 1027–1069 | Lemma 9: deletions via Thomassé–Yeo (τ ≤ (5n + 4m)/21 for 4-uniform hypergraphs) | Right. *Wording (F3):* "keeps all three internal neighbours" holds for rows that are high **after** recomputation, which the statement specifies. The citation is used within its hypotheses. |
| 12 | 1071–1177 | Lemma 10: colouring a part, 2p ≥ e − b | Right. *Terse (T5-d):* a remaining high row can touch a high row that was treated at a triple contact. That contact is with a terminal edge of a low chain, so "maximum degree two" still holds. CHECKING.md now says so. |
| 13 | 1180–1258 | Two extra triples (supports, prescriptions, Hall slack) | Right |
| 14 | 1260–1305 | n₅ = n₆ = 0: paired triangles, (four:dimers) | Right |
| 15 | 1308–1341 | Few triangles with B nonempty (f ≤ 3) | Right. *Terse (F4):* the f = 3 replacement bound is not derived; `tri3.py` gives the minimum 9/4 ≥ 13/6. |
| 16 | 1343–1377 | B empty: contraction, 4-edge-colouring, ≥ 2 per triangle | Right. *Terse (T5-e):* 13/24 is P(E₁ ∪ E₂) for two intersecting lists; Bonferroni gives 5/8; only ½ is needed. CHECKING.md gives the 13/24. |

Corollary 11 (L1379ff., the separating examples above the Turán number) was skimmed only. It is not used in either theorem.

## 7. Conclusion for the reviewer

**The two items left open on 20 December:**
- **Sections 2–5 cover every case of Theorem 1.** Yes.
  - The written reduction leads exactly to the enumerated objects (§4).
  - The only steps of §2 that were hand-only are now Lean theorems (`starLists`, `strictExpansion`), and so is the closed-neighbourhood payment of §3 (`closed_paid`).
  - The historical two-root check used Python code independent of C++ and JavaScript. The nonadjacent pair and exception counts agree exactly with C++.
- **Theorem 5.** No false step in §6.

**What needs attention:**
- **No real error found.**
- Two wording fixes (F2 in §3, F3 in Lemma 9) and terse places (T1-a, T1-b, T1-c, T1-e, T1-f, T5-a, T5-d, T5-e, F4). CHECKING.md (24 Dec) already supplies the fill for T1-a, T1-b, T1-c, T1-e, T1-f, T5-a, T5-d and T5-e. F2, F3 and F4 remain.

**Honest limits:**
- Both theorems are conditional on [nine] (xhqdnr) and [ten] (u3qaa6), which are PARTIAL at EPAD. The ceiling for this row is set upstream.
- Theorem 5 remains a written argument of about 730 lines; only Lemma 6 parts 1–2 are in Lean.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude. Standalone replay and reproducibility update with assistance from OpenAI Codex.
