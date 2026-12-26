"""Independent replay of Section 3, item 3, nonadjacent roots.

The default mode enumerates the soft profiles directly and checks both
quick-test conventions. Add --stars to recover the profiles through the
single-star filter as well. Python 3.10+, standard library, one process.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product


COLORS = range(5)
LISTS = tuple(frozenset(s) for k in range(2, 6) for s in combinations(COLORS, k))
ORDER = {s: i for i, s in enumerate(LISTS)}
RENAMINGS = [{L: frozenset(p[c] for c in L) for L in LISTS}
             for p in permutations(COLORS)]
COLOR_EDGES = tuple(combinations(COLORS, 2))


def check(ok, *info):
    if not ok:
        raise RuntimeError(info)


def strict(S):
    return all(len(frozenset().union(*part)) > k
               for k in range(1, len(S)+1) for part in combinations(S, k))


def representatives(d):
    # The first eligible multiset in size-then-lexicographic order.
    seen = set()
    for S in combinations_with_replacement(LISTS, d):
        if S in seen or not strict(S):
            continue
        for perm in RENAMINGS:
            seen.add(tuple(sorted((perm[L] for L in S), key=ORDER.__getitem__)))
        yield S


def labelled(S):
    # Distinct tuples in this orbit, including all slot permutations.
    labels = set()
    for perm in RENAMINGS:
        labels.update(permutations(perm[L] for L in S))
    return labels


def soft(S):
    B = frozenset().union(*S)
    return len(B) == len(S)+1 and min(sum(c in L for L in S) for c in B) == 2


def profiles():
    reps = {d: list(representatives(d)) for d in range(1, 5)}
    check([len(reps[d]) for d in reps] == [4, 18, 78, 292], "strict orbits")
    chosen = {d: [S for S in reps[d] if soft(S)] for d in reps}
    check([len(chosen[d]) for d in chosen] == [0, 1, 7, 118], "soft orbits")
    print("Strict orbits 4 18 78 292. Soft orbits 0 1 7 118.", flush=True)
    return reps, chosen


# Optional Section 2.3 check, retaining graphs with no payable matching.
def matching_payable(edges):
    def cover(rest, k):
        if not rest:
            return True
        if not k:
            return False
        return any(cover([e for e in rest if v not in e], k-1) for v in rest[0])

    def search(first, used, chosen):
        if chosen:
            need = [e for e in edges if e not in chosen and
                    (e[0] in used or e[1] in used)]
            if cover(need, len(chosen)):
                return True
        for j in range(first, len(edges)):
            a, b = edges[j]
            if a not in used and b not in used:
                if search(j+1, used | {a, b}, chosen | {edges[j]}):
                    return True
        return False

    return search(0, set(), set())


def stars(reps, chosen):
    survivors = graphs = 0
    retained = set()
    for d in (1, 2, 3):
        for S in reps[d]:
            edges = [(c, i+5) for i, L in enumerate(S) for c in L]
            for mask in range(1 << len(COLOR_EDGES)):
                graphs += 1
                Q = [e for j, e in enumerate(COLOR_EDGES) if mask >> j & 1]
                if not matching_payable(edges + Q):
                    survivors += 1
                    active = frozenset().union(*S, *Q)
                    retained.add((S, len(active)))
    check((graphs, survivors, len(retained)) == (102400, 6017, 42), "single-star count")
    fourth = [S for S in reps[4] if all(sum(c in L for L in S) >= 2 for c in COLORS)]
    check(len(fourth) == 133, "fourth degree")
    retained.update((S, 5) for S in fourth)
    check(len(retained) == 175, "profile count")
    recovered = {S for S, b in retained if b == len(S)+1 and
                 any(sum(c in L for L in S) == 2 for c in frozenset().union(*S))}
    check(recovered == {S for group in chosen.values() for S in group}, "soft mismatch")
    print("Single-star graphs", graphs, "survivors", survivors, "profiles", len(retained),
          "same 126 soft profiles.", flush=True)


class Moves:
    """One bit for each pair of injections differing in every slot."""

    def __init__(self, d):
        injections = list(permutations(COLORS, d))
        self.moves = [(f, g) for f in injections for g in injections
                      if all(a != b for a, b in zip(f, g))]
        self.all = (1 << len(self.moves))-1
        self.at = [[[0]*5 for _ in range(d)] for _ in range(2)]
        for bit, move in enumerate(self.moves):
            for r, assignment in enumerate(move):
                for i, c in enumerate(assignment):
                    self.at[r][i][c] |= 1 << bit
        # The masks in any one round and slot are disjoint.
        self.allowed = [{L: sum(self.at[0][i][c] for c in L) &
                            sum(self.at[1][i][c] for c in L) for L in LISTS}
                        for i in range(d)]
        self.pays = [[self.at[0][i][c] | self.at[1][i][c] for c in COLORS]
                     for i in range(d)]

    def quick(self, S):
        # A nonzero intersection for some omitted active colour certifies
        # payment of all its occurrences by this root alone.
        allowed = self.all
        for i, L in enumerate(S):
            allowed &= self.allowed[i][L]
        paid = 0
        for c in frozenset().union(*S):
            mask = allowed
            for i, L in enumerate(S):
                if c in L:
                    mask &= self.pays[i][c]
            paid |= mask
        return paid

    def choices(self, S):
        mask = self.quick(S)
        while mask:
            bit = mask & -mask
            yield self.moves[bit.bit_length()-1]
            mask ^= bit

    def compatible(self, choices, aligned):
        # Choices at the first root. Bits on the output are at the second.
        answer = 0
        for f, g in choices:
            banned = 0
            for i in aligned:
                banned |= self.at[0][i][f[i]] | self.at[1][i][g[i]]
            answer |= self.all ^ banned
        return answer


@lru_cache(maxsize=384)
def payments(S):
    # Independent of the bitsets. A second injection at the opposite
    # root can pay at most one missing incidence of a fixed omitted colour.
    inj = [f for f in product(*S) if len(set(f)) == len(S)]
    out = set()
    for w in frozenset().union(*S):
        slots = [j for j, L in enumerate(S) if w in L]
        for f in inj:
            for g in inj:
                if any(a == b for a, b in zip(f, g)):
                    continue
                miss = [j for j in slots if f[j] != w and g[j] != w]
                if not miss:
                    out.add((f, g, -1, -1))
                elif len(miss) == 1:
                    out.add((f, g, miss[0], w))
    return tuple(out)


def full(A, B, aligned, cross):
    left = payments(A)
    right = payments(B)
    for f, g, i, w in left:
        if i >= 0 and not (cross and i in aligned):
            continue
        for h, j, k, v in right:
            if k >= 0 and not (cross and k in aligned and g[k] == v):
                continue
            if i >= 0 and j[i] != w:
                continue
            if all(f[r] != h[r] and g[r] != j[r] for r in aligned):
                return True
    return False


def fallback(A, B, counters):
    slots = tuple(range(len(A)))
    check(not full(A, B, slots, False), "quick disagreement")
    possible = tuple(i for i in slots if len(A[i] | B[i]) >= 3)
    useful = tuple(i for i in possible if A[i] & B[i])
    reduced = full(A, B, possible, False)
    counters["strict"] += 1
    counters["relaxed"] += not reduced
    counters["hist", reduced, len(possible), len(useful)] += 1
    if reduced:
        check(len(possible) < len(slots), "missing identical doubleton")
    for r in range(len(possible)+1):
        for I in combinations(possible, r):
            ok = full(A, B, I, True)
            if reduced:
                check(ok, "relaxed quick did not lift")
            else:
                counters["python_subsets"] += 1
                counters["python_fail"] += not ok
            if all(i in useful for i in I):
                counters["cpp_subsets"] += 1
                counters["cpp_fail"] += not ok
            if not ok:
                witnesses = sum(len(A[i]) == len(B[i]) == 2 and bool(A[i] & B[i]) for i in I)
                check(len(A) == len(B) == 4 and witnesses >= 2, "item 3", A, B, I)
                counters["witnesses", witnesses] += 1


def controls(bank):
    # Small literal tests, without the bitset or one-missing-incidence shortcut.
    def parse(text):
        return tuple(frozenset(map(int, L)) for L in text.split())

    def assignments(S):
        inj = [f for f in product(*S) if len(set(f)) == 4]
        for f, g in product(inj, repeat=2):
            if all(a != b for a, b in zip(f, g)):
                yield f, g

    def paid(S, f, g, other, shared):
        return any(all(c not in L or f[i] == c or g[i] == c or
                       (i in shared and other[i] == c) for i, L in enumerate(S))
                   for c in frozenset().union(*S))

    def direct(A, B, aligned, cross):
        shared = aligned if cross else ()
        for (f, g), (h, j) in product(assignments(A), assignments(B)):
            if all(f[r] != h[r] and g[r] != j[r] for r in aligned):
                if paid(A, f, g, j, shared) and paid(B, h, j, g, shared):
                    return True
        return False

    def test(A, B, I, target):
        check(strict(A) and soft(A) and strict(B) and soft(B), "bad fixture")
        quick = bool(bank.compatible(bank.choices(A), I) & bank.quick(B))
        check(quick == target[0], "mask control", A, B, I)
        for cross, ok in enumerate(target):
            check(direct(A, B, I, cross) == full(A, B, I, cross) == ok,
                  "payment control", A, B, I, cross)

    A = parse("01 02 34 1234")
    B = parse("04 24 0123 13")
    test(A, B, (0, 1), (False, False))        # two witnesses
    test(A, B, (0, 2), (True, True))
    test(A, parse("12 24 03 0134"), (0, 1, 2), (False, False))  # three
    test(parse("01 234 0234 01234"), parse("04 0123 23 14"),
         (0, 3), (False, True))               # opposite payment is necessary
    for other, I in [("01 12 0234 34", (1, 2, 3)), ("01 12 34 0234", (1, 3))]:
        test(A, parse(other), I, (True, True))
        check(not direct(A, parse(other), range(4), False), "impossible slot")
    print("Direct payment controls passed.", flush=True)


def check_quick(chosen, banks):
    # For every representative, compare the whole set of locally paying
    # injection pairs with an enumeration by Cartesian products.
    for d, bank in banks.items():
        for S in chosen[d]:
            local = {(f, g) for f, g, i, _ in payments(S) if i < 0}
            check(local and set(bank.choices(S)) == local, "quick mask", S)
    print("All 126 local move sets agree with direct enumeration.", flush=True)


def run(d1, d2, chosen, banks):
    slots = tuple(range(d1))
    first = [(A, banks[d2].compatible(banks[d1].choices(A), slots)) for A in chosen[d1]]
    # These groups reconstruct the historical five runs, in a single process.
    groups = [Counter() for _ in range(5)]
    rows = [(A, mask, groups[j % 5]) for j, (A, mask) in enumerate(first)]
    n = 0
    for S in chosen[d2]:
        for B in labelled(S):
            n += 1
            mask = banks[d2].quick(B)
            check(mask, "no local assignment", B)
            for A, compatible, group in rows:
                if not mask & compatible:
                    fallback(A, B, group)
    check(n == {3: 1080, 4: 118500}[d2], "second root count", d2, n)
    counts = Counter()
    for j, group in enumerate(groups):
        group["pairs"] = len(first[j::5])*n
        counts.update(group)
    print(f"({d1},{d2}) {len(first)} x {n} = {counts['pairs']} pairs. "
          f"Fallbacks C++ {counts['strict']}, Python {counts['relaxed']}.", flush=True)
    if d1 == d2 == 4:
        runs = [(g["pairs"], g["pairs"]-g["relaxed"], g["python_subsets"],
                 g["python_fail"]) for g in groups]
        check(runs == [(2844000, 2843112, 14208, 3456),
                       (2844000, 2843112, 14208, 3456),
                       (2844000, 2843004, 15936, 3456),
                       (2725500, 2724504, 15936, 3456),
                       (2725500, 2724800, 11200, 2304)], "historical groups", runs)
    else:
        check(counts["strict"] == 0, "unexpected fallback", d1, d2)
    return counts


def verify(total):
    expected = Counter({
        "pairs": 14820060, "strict": 5476, "relaxed": 4468,
        "cpp_subsets": 79520, "python_subsets": 71488,
        "cpp_fail": 16128, "python_fail": 16128,
        ("hist", True, 2, 2): 8, ("hist", True, 3, 3): 1000,
        ("hist", False, 4, 4): 4468,
        ("witnesses", 2): 16064, ("witnesses", 3): 64,
    })
    check(total == expected, "missing or extra counts", expected-total, total-expected)
    print("C++-only fallbacks by impossible slots:",
          "one", total["hist", True, 3, 3], "two", total["hist", True, 2, 2])
    for name in ("cpp", "python"):
        print(name, "subsets", total[name+"_subsets"], "exceptions", total[name+"_fail"])
    print("Failures by witnesses: two", total["witnesses", 2],
          "three", total["witnesses", 3])
    print("PASS:", total["pairs"], "nonadjacent pairs, no violation of item 3.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stars", action="store_true", help="also check single-star filtering")
    flags = parser.parse_args()
    reps, chosen = profiles()
    if flags.stars:
        stars(reps, chosen)
    banks = {d: Moves(d) for d in (2, 3, 4)}
    controls(banks[4])
    check_quick(chosen, banks)
    total = Counter()
    for d1, d2 in ((3, 3), (3, 4), (4, 4)):
        total.update(run(d1, d2, chosen, banks))
    verify(total)


if __name__ == "__main__":
    main()
