"""Path in a pair link, with contacts off both successive stars."""
from itertools import combinations


def check(ok, why):
    if not ok:
        raise ValueError(why)


def hit(t, faces):
    return any(g <= t for g in faces)


def touches(t, u):
    return len(t & u) >= len(t) - 1


def lift(k, family, m, c, x, outside):
    left = {t for t in family if any(touches(t, u) for u in m)}
    check(all(hit(t, c) for t in left - m), "weak reduction")
    up = {t | {x} for t in family} | set(outside)
    n = {t | {x} for t in m}
    b = {g | {x} for g in c if x not in g}
    a = m | b
    check(all(len(t) == k+1 for t in up) and all(len(g) == k for g in a), "rank")
    check(len(n) == len(m) and not any(touches(s, t) for s,t in combinations(n, 2)), "packing")
    check(len(a) <= k * len(n), "price")
    need = {t for t in up if any(touches(t, u) for u in n)}
    check(all(hit(t, a) for t in need), "lifted cover")
    check(any(not hit(t, b) for t in need - n), "missing opposite purchases")
    check(any(not hit(t, m) for t in need - n), "missing lifted purchases")
    return up, n, a


def rows(*words):
    return {frozenset(map(int, s)) for s in words}


if __name__ == "__main__":
    u, n, a = lift(2, rows("12","23","34"), rows("12","34"), rows("2"),
                   7, rows("125","346"))
    lift(3, u, n, a, 8, rows("7129","7340"))
    print("PASS 2 successive lifts, 4 dropped-purchase controls")
