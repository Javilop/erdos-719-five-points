# Nonadjacent soft roots in Section 3, item 3

The [25 December guide](VERIFICATION-GUIDE-6tb3g3.md) reported an independent
enumeration. This supplement makes the **nonadjacent** part reproducible and
explains the two different fallback counts. From the repository root, with
Python 3.10 or later, run

```sh
python3 -I -B ci/nonadjacent.py --stars
```

[The script](ci/nonadjacent.py) uses one process and only the standard
library. It builds all data in memory and needs no files from an earlier
run. Omitting `--stars` skips the single-star graph filter but checks the
same pairs. This is a separate command from `verify.py` and the existing
workflow.

A successful run ends with
`PASS: 14820060 nonadjacent pairs, no violation of item 3.`
Any count mismatch, failed control or counterexample raises an error.
The 16,128 exceptions are **pair and identification choices for which
the assignment search fails**. In each such case the degrees and number
of witnesses satisfy the conclusion. These counts use labelled objects
with multiplicities and do not count distinct counterexamples.

## From stars to pairs

The line references below apply to [paper.tex](paper.tex) and
[verify.cpp](verify.cpp) at `6579bc07b7369abe0325f5bfefaa773b79a6bedb`.
Both files are unchanged by this supplement.

1. A slot carries a subset of the five colours. By strict expansion
   (paper lines 212–238), every nonempty selection of slots has union
   larger than its cardinality. In particular every list has size at
   least two. The function `representatives` takes multisets of lists
   from the 26 possible subsets of sizes 2 through 5. It tests expansion
   on every subfamily. After accepting a multiset it marks every one of
   its colour renamings, sorting the slots again after each renaming.
   This selects one representative per orbit under both symmetries.
2. On a tight star with degree d there are d+1 active colours. Expansion
   on all slots forces the list union to equal the active colours. Each
   occurs at least twice, and softness means at least one occurs exactly
   twice. Thus testing for support size d+1 and minimum multiplicity two
   on that support includes every required star. It makes no assumption
   that each candidate extends to a global example.
3. With `--stars`, `stars` compares this entire set with the output
   of the graph filter (paper lines 219–223 and 247–253). For d at most
   three, attach each of the 1,024 graphs Q on the five colours to the
   slot incidences. The function `matching_payable` tries nonempty
   matchings J by adjoining disjoint edges in increasing index order.
   For every edge outside J touching J, at least one of its endpoints
   must be covered. Branch on the two ends of the first remaining edge
   and decrease the budget from |J| by one per selected vertex. Reject
   if such a cover exists for some J. Isolated colours affect neither
   test and are absent from the union of lists and Q endpoints used
   for the active count b. Of 102,400 graphs, 6,017 survive, giving
   42 distinct (representative, b) profiles. Degree four adds all 133
   strict orbits with all five multiplicities at least two, hence 175
   profiles. Select b = d+1 with some multiplicity two. The script tests
   set equality with the direct route, including the degree-two orbit.

| Degree | Strict orbits | Soft orbits | Ordered, labelled right stars used |
|---|---:|---:|---:|
| 1 | 4 | 0 | — |
| 2 | 18 | 1 | — |
| 3 | 78 | 7 | 1,080 |
| 4 | 292 | 118 | 118,500 |

For item 3, only degrees at least three enter. Exchange roots to put the
smaller degree first. Fix the left representative and expand the right
one by all 120 colour permutations and all slot permutations, removing
identical tuples within the orbit. Different orbits cannot overlap.
Any partial matching of exterior slots can now be represented by
identifying a subset of equal indices. Indeed, put each matched right
slot at its partner's index and fill the remaining positions arbitrarily.
The equal-degree case includes both orders of the two orbit types.
This gives the convention of `isolated` (C++ lines 301–325).

| Degrees | Left × right | Pairs | C++ quick failures | Python quick failures |
|---|---:|---:|---:|---:|
| (3,3) | 7 × 1,080 | 7,560 | 0 | 0 |
| (3,4) | 7 × 118,500 | 829,500 | 0 | 0 |
| (4,4) | 118 × 118,500 | 13,983,000 | 5,476 | 4,468 |
| Total | | **14,820,060** | **5,476** | **4,468** |

## What is tested at each alignment

See the paper, lines 317–355 and 365–397. Each root has two injections
f and g into the colours, one per round. Both respect the lists and
change colour in each slot. On each identified slot, the roots must
differ in the first round and differ in the second. There is no common
root edge in this case. Each root chooses an active colour w to omit.
For each occurrence of w in slot i, at least one of the following must hold.

- f(i) = w at that root, removing the triple before round two.
- g(i) = w at that root.
- Slot i is identified and the **other root's second** choice there is w.

The quick test forbids the last option. In `Moves`, each bit stands for
one pair (f,g) of injections differing in all slots. Intersect the list
masks, intersect the masks for paying every occurrence of w locally,
then take the union over w. To compare roots, for each paying left pair
remove the right bits sharing a colour in the same round at any tested
index. Union the surviving right bits over the left choices. A nonempty
intersection with the right local mask proves success. With no reliance
on another root, the same choices still work if any tested identifications
are dropped.

For each failure of the stricter quick test, `payments` starts afresh
from Cartesian products of the lists and `full` checks the failure
again. Two missing occurrences of the same omitted colour cannot both
be supplied by the other root's second injection. Thus only zero or one
missing occurrence need be retained. With zero, the omission can be
forgotten. With one, keep its slot and colour and check the last rule
above. The script tests both directions of payment and both rounds of
conflicts for each subset. If the full test fails, count the identified
slots with intersecting lists of length two. Check that both degrees
are four and that at least two such witnesses occur.

## Why 5,476 and 4,468 are consistent

The C++ quick test (`twophase`, lines 216–226) enforces distinct choices
at **all** aligned indices. The earlier Python run enforces them only
when the two lists have union of size at least three. As both lists have
size at least two, the excluded case is precisely two identical doubletons.
Such slots cannot be identified, by strict expansion at their putative
common neighbour. Dropping those constraints is therefore safe.

For the full subset search, C++ also skips disjoint lists (lines 277–299).
These cannot conflict, transfer payment or contribute a witness.
The script keeps separate counts for both conventions. Among all 5,476
strict quick failures there is no disjoint aligned pair of lists. The
entire difference comes from identical doubletons.

| Impossible indices | Pairs | Python quick test | C++ subset tests | Python subset tests | Full failures |
|---:|---:|---|---:|---:|---:|
| 2 | 8 | passes | 8 × 4 | 0 | 0 |
| 1 | 1,000 | passes | 1,000 × 8 | 0 | 0 |
| 0 | 4,468 | fails | 4,468 × 16 | 4,468 × 16 | 16,128 |
| Total | **5,476** | | **79,520** | **71,488** | **16,128** |

The script explicitly verifies all 8,032 extra subset successes. The
remaining 16,128 full failures split into **16,064 with two witnesses**
and **64 with three**. There are zero violations. The Python convention
therefore gives 13,978,532 quick successes at degree (4,4), as in §5.3
of the guide.

## Controls and scope

- `check_quick` compares the whole local move set of every one of the
  126 representatives with Cartesian enumeration. The colour and slot
  symmetries preserve this comparison.
- `controls` tries small examples directly, testing every occurrence
  without the one-missing-occurrence shortcut. For example, take ordered
  lists (01, 02, 34, 1234) and (04, 24, 0123, 13), where 01 means
  {0,1}. With zero-based indices {0,1} the full test fails and both
  slots witness. With {0,2} local payment succeeds. A separate example
  needs payment from the opposite root. Other controls exercise three
  witnesses and both counts of impossible indices.
- The script also compares the numbers of pairs, quick successes,
  subset tests and full failures separately with each of the five
  historical groups, indexed by the left representative modulo five.
- This replay covers the nonadjacent test of Section 3, item 3, and
  optionally the profile filter. It does not rerun adjacent roots, the
  coefficient certificate or the proof of Theorem 5. The inputs at nine
  and ten ([xhqdnr](https://erdosproblemaday.com/submission/xhqdnr)
  and [u3qaa6](https://erdosproblemaday.com/submission/u3qaa6)) remain
  separate hypotheses of the paper's arguments.

Javi Lopez, with assistance from Anthropic's Claude on the original
Python checks and OpenAI Codex on this standalone replay, controls and
comparison. The replay adapts the author's earlier enumeration. It is
independent of the C++ and JavaScript implementations and does not
constitute an external review.
