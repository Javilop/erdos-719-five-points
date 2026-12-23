"""Small independent controls on the Hall and component deductions in LinkGeometry.lean."""
from itertools import combinations


def check(ok, why):
    if not ok:
        raise ValueError(why)


def graph(n,missing):
    return {frozenset(e) for e in combinations(range(n),2) if e not in missing}


def irreducible(g):
    v=set().union(*g)
    for k in range(1,len(v)//2+1):
        for m in combinations(g,k):
            u=set().union(*m)
            if len(u)!=2*k:
                continue
            need={e for e in g-set(m) if e&u}
            if any(all(e.intersection(c) for e in need) for c in combinations(v,k)):
                return False
    return True


def neighbours(g,i):
    return {y for e in g for x,y in (tuple(e),tuple(reversed(tuple(e)))) if x in i}


if __name__=="__main__":
    g=graph(5,{(0,1)})
    i={0,1}
    n=neighbours(g,i)
    check(irreducible(g) and n=={2,3,4},"tight example")
    check(all(len(neighbours(g,{x})&i)==2 for x in n),"tight two")
    # Without separation a paid edge in the neighbourhood falsely contributes +1.
    check(all(e&n for e in g) and frozenset((2,3)) in g and len(i)+1>=len(n),"separation")
    h=graph(5,{(0,1),(0,2)})
    check(not irreducible(h) and neighbours(h,i)==n and len(neighbours(h,{2})&i)==1,
          "irreducibility needed")
    # Delete the common four vertices of a 5-clique and a 6-clique.
    q=graph(7,{(4,5),(4,6)})
    check(irreducible(q),"join")
    z={0,1,2,3}
    check(neighbours(q,{4})==z and {e for e in q if not e&z}=={frozenset((5,6))},
          "one deficient component plus one perfectly matched component")
    check(1+1<len(z),"deletion")
    # At the forbidden equality the disjoint matching realises a weak payment.
    q={frozenset((0,1)),frozenset((0,2)),frozenset((1,3)),frozenset((3,4))}
    z={0,1}
    m={frozenset((0,2)),frozenset((3,4))}
    check(not irreducible(q) and m<=q and all(e&z for e in q-m),"sharp failure")
    print("PASS tight and mixed deletion examples, separation and irreducibility controls")
