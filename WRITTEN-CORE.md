# The written arguments for Theorems 1 and 5

The proofs have separate starting points. **[Theorem 1](paper.tex#L92-L100)** gives a local reduction for a triple family met by five points. **[Theorem 5](paper.tex#L652-L675)** gives a cover for the family of all tetrahedra when four points miss only a packing. The second proof can be read independently of the first and all its computations.

| Review route | Sections |
|---|---|
| Payments and what the star tests must certify | I.1–I.3 |
| From local outputs to the contradiction | I.4–I.6 |
| The four-centre projection and the deletion bound | II.1–II.3 |
| List colourings, extra triples and the last cases | II.4–II.6 |

**Short replay of the archived C++ checker.** From the repository root, with C++20, these commands run the star, root and coefficient checks. Use the full mode here. The `--numeric` switch would skip the pair counts.

~~~sh
build=$(mktemp -d)
c++ -O3 -std=c++20 verify.cpp -o "$build/check"
"$build/check" certificate.txt
~~~

Look for `nonadjacent pairs 14820060 fallback 5476 alignments 79520 exceptions 16128` and a final `OK`. This uses the original [C++ implementation](verify.cpp#L277-L325). The [separate Python check](NONADJACENT.md) also distinguishes two and three witnesses.

## Inputs and common conventions

A face of a $k$-set is a $(k-1)$-subset. Distinct members touch if they share a face. A packing has no such pair of members. Write $\nu$ for maximum packing size and $\tau$ for minimum size of a face cover. In a triple family these use **pairs**. A point transversal meets every member in at least one vertex.

The two earlier inputs concern arbitrary triple families $R$ with $p=\nu(R)$.

* **N9** ([Lopez, Theorem 1](https://github.com/Javilop/erdos-719-link-covers/blob/15abfac3ed5bbeb6ff795d2143eb126435fd45c9/nine.tex#L61-L71)). For $p\le9$ the whole family costs at most $2p$ pairs.
* **D10** ([Lopez, Theorem 1](https://github.com/Javilop/erdos-719-twenty-one/blob/7f4d3796490836b8f25d132d1f7ee476b7de6757/paper.tex#L59-L66)). For $p=10$ some maximum packing $P$ satisfies $\tau(R\setminus P)\le2p$. Only the packed members are deleted.

Part I also uses three finite checks, specified where they enter. Part II uses the local graph lemmas of §6. An elementary deletion estimate in II.3 suffices in place of the sharper transversal bound in Lemma 9. Both parts use Hall's and Vizing's theorems.

## I. The five-point reduction

### I.1. The contradiction hypothesis and the two payments

Let a nonempty family $T$ of triples have a point transversal $X$, padded to size five. Suppose that **no** nonempty packing $M$ has all its outside contacts covered by $2|M|$ pairs. A maximum packing touches every outside triple, so for $p=\nu(T)$
$$
 \tau(T)\ge\tau(T\setminus P)\ge2p+1
 \quad\text{for every maximum }P,\qquad p\ge11
$$
by N9 and D10. In particular paying for a packing **and** its contacts at twice its size is impossible.

[The two-step test](paper.tex#L179-L199) allows two extra pairs initially. Suppose a packing of size $m\ge p-10$ and its contacts cost at most $2m+2$. If it does not extend to a maximum packing, the untouched family packs at most $p-m-1\le9$. N9 would cover all of $T$ within $2p$. Thus extend to $P$. Now work in $T\setminus P$, retaining the outside contacts. A packing there of size $j\ge p-9$ and a payment of $2j$ covering it and its contacts would leave a family packing at most $p-j\le9$. N9 would cover $T\setminus P$ within $2p$. This explains both size thresholds and why the second payment must include its packing.

### I.2. The single-star input

The vertices outside $X$ form a graph $D$ with edge $zw$ for each nonempty list $L_{zw}=\{i\in X:zwi\in T\}$. Write $e=|E(D)|$. Its edges and the ten pairs of colours cover $T$, giving $2p-e\le9$.

At a vertex $z$ of positive degree $d$, the graph link has the $d$ exterior neighbours as independent slots, their lists as colour neighbourhoods, and an internal graph $Q$ on the $b$ active colours. In a graph link a **payment** is a nonempty matching $J$ and at most $|J|$ vertices meeting every edge outside $J$ incident to its ends. This is impossible. Buy the edges of $J$ as pairs and adjoin $z$ to the paid vertices. These purchases cover the lifted packing, its contacts away from $z$ and those through $z$.

In any such graph every nonempty independent set expands strictly. A smallest violation has a matching onto its neighbourhood by Hall. Indeed deleting the neighbours in the set of a Hall-deficient subset of the neighbourhood would leave a smaller violation. Paying the neighbourhood now works. Thus every nonempty collection of slots has union larger than its size and $d<b\le5$. At equality $b=d+1$ call the star **tight**. All active colours occur in the lists. If one occurs once, match its slot to it and match the other slots avoiding it by strict expansion. The other $d$ colours pay for the matching. Thus multiplicities are at least two. On tight stars call multiplicity two soft and multiplicities two or three medium. A soft star has a soft colour.

**Finite input S** ([single stars](paper.tex#L241-L297)). For $d\le3$ add every graph on the five colours to the incidences, discard isolated colours and exclude graphs admitting a payment. For $d=4$ the strict union and multiplicity conditions suffice as a superset. This gives 175 profiles of lists and $b$. The outputs used are the following.

* Two intersecting doubletons require degree four.
* At $d=3,b=5$ a list shorter than five forces $p\ge14$.
* For $p\le12$ at a non-tight star, any $d$ used colours leave an edge of $Q$ on unused colours.
* At a non-tight star with a doubleton, give the slots a random injection into five colours. Retain the names on their lists. With probability at least $1/2$, **every** proper filling from the lists of any subset of the failed slots still leaves an edge of $Q$ on unused colours.

For the two outputs involving $p$, the [matching test](paper.tex#L255-L284) uses $k=4,3$ respectively. If $p\le9+k$, the first maximal matching has size at least $k-1\ge p-10$ and costs at most twice its size plus two after lifting. No extension adds another triple through the root by maximality. Hence precisely the matched edges are removed in the link. The second matching there has size at least $k\ge p-9$ and its lift costs at most twice its size, impossible by I.1.

### I.3. Why assignments give the root restrictions

Take $a=1$ or $2$ tight roots, $c$ edges between them and $t$ distinct incident edges. Proper list choices give $t$ packed triples. Pay every active colour paired with its root and every chosen colour paired with its non-root endpoint. The cost is
$$
 (t-c)+\sum_{\rm roots}(d+1)=(t-c)+(t+c)+a=2t+a .
$$
This covers every triple through a root and every contact elsewhere. No extension can add a triple at a root. All exterior slots are occupied and just one active colour there is unused.

Saving one root payment per root gives an immediate contradiction if the closed neighbourhood stays covered. Alternatively, when $p\le9+t$, use the full payment first, extend by I.1, then make new proper choices differing on **each** edge. The new triples survive. Save one payment per root this time. The [coverage test](CHECKING.md) is exact for the purchases used here.

* An occurrence of an omitted colour on a root-to-exterior edge is harmless if chosen there first, since that triple is gone. Otherwise it must be paid by a second choice at the same exterior endpoint.
* On the common edge, equal omissions in its list are allowed only at the first colour. This also covers the second chosen triple. A triple with two colours at a root keeps at least one paid pair.
* Contacts off the roots use paid opposite pairs. In a single round there are no deleted first choices and only current opposite pairs can help.

**Finite input R** ([root tests](paper.tex#L352-L414)). The four outputs below apply to tight roots. In the last two rows both degrees are at least three. A witness is a common neighbour with intersecting doubleton lists towards the roots.

| Hypotheses | Necessary consequence |
|---|---|
| Common list of size at least three | No distinct colours in it can be soft at opposite ends |
| Soft star of degree $d$ | $p\ge10+d$ |
| Both soft and $p\le9+d_1+d_2-c$ | Both degrees four, at least one witness if adjacent and two otherwise |
| Adjacent, $p\le8+d_1+d_2$, common list of size at least four with distinct colours medium at opposite ends | A witness and at least one soft root of degree four |

All orders of the second star put any partial matching of exterior slots at equal indices. Thus subsets of aligned slots cover every identification. Success using only local payments and requiring both rounds to differ across every aligned pair works for every subset. Otherwise test the actual subsets with cross-payments. Equal doubletons cannot be identified by strict expansion. The [nonadjacent replay](NONADJACENT.md) counts 14,820,060 labelled pairs and 16,128 **pair-and-subset** failures of the full test. Of these 16,064 have two witnesses and 64 have three. These are instances of the third conclusion.

### I.4. Paying for the global corrections

A witness has degree four by S. Its intersecting doubletons are distinct and use three colours. The other two slots must each contain both missing colours by the multiplicity bound. Those **two particular colours** are soft. A further doubleton can only be the complementary pair, and at most one copy can occur. Thus a witness certifies at most one pair. Every list of size at least three at that witness contains both missing colours.

Let $s$ count degree-four soft stars. For $p\le16$, R requires at least $\binom s2$ witnesses plus one more per nonedge, all drawn from these $s$ vertices. Hence $s\le3$. Two alone lack a third vertex to witness them. At three they form a triangle with each witnessing the opposite pair. All witness capacity is used. Thus R's last row cannot occur. Its conclusion would force its pair into this triangle, where all three lists have length two.

At $p=17$ the nonedges require two witnesses each. Thus $\binom s2\le2s+s/2$ and $s\le6$. Equality forces every vertex to be a witness with all four neighbours among the six. A list of length at least three at one witness then joins two witnesses, each offering two soft colours there, contrary to R's first row. Such a list exists by the doubleton argument. Hence $s\le5$.

For degree-three soft stars R permits at most one through $p=14$ and a clique of size at most four at $p=15$. Through $p=15$ degrees three and four cannot both be soft. When $p=11$ and all stars are tight none is soft. A degree-three star then repeats a four-list three times. Its neighbour must have degree four with all four common colours on every slot, by the excluded medium configuration. The fifth colour must occur on the three other slots. Consequently $3u\le v$ for the numbers $u,v$ of degree-three and degree-four stars. Since $3u+4v=26$ is then impossible, $e\ge14$. This accounts for [the exceptional lower bound](paper.tex#L416-L450).

### I.5. Why the endpoint calculation is a lower bound

[Properly colour $D$](paper.tex#L452-L509) with five classes and randomly permute their names. Keep an edge with its name if listed. On all one-colour triples avoiding these first choices take a random order and retain each triple earlier than all its competitors sharing a pair. This is a packing.

Fix colour $i$ on a list $L$ of length $\ell<5$, with endpoint multiplicities $a,a'$. First-round selection has probability $1/5$. Second-round availability needs a failed name and an allowed class for $i$. There are $5-\ell$ failed names and at most $a+a'-2$ forbidden classes among four. Thus availability has probability at least $(5-\ell)(6-a-a')_+/20$.

Conditioned on availability, the failed name and the class carrying $i$ are uniform independently on these two allowed sets. Each other slot $K$ containing $i$ uses one of the three remaining classes. Its success probability is
$$
 \frac{|K|-1-|K\setminus L|/(5-\ell)}{3}.
$$
This removes the competitor using $i$ there. A success with a name in $K\cap L$ also removes the competitor with that name on the original edge. This latter event has probability $(|K\cap L|-1)/3$. Charge half of it at each end because a given name can occur only once per end. The first removals use distinct other edges. No independence across ends is needed.

Sum the first term and the half charge over other slots at one end to obtain $Z$. Use $z=\lfloor6Z\rfloor$, or the weaker zero for $a=4$. Define $z'$ similarly. The expected surviving competitor count including the candidate is at most
$$
 D_0=\ell+a+a'-2-(z+z')/6 .
$$
With $j$ competitors the chance of winning is $1/j$. Convexity therefore gives at least $1/D_0$ when needed.

**Finite input C** ([endpoint and star inequalities](paper.tex#L511-L536), [certificate](certificate.txt)). For $a+a'<6$ the tables check $D_0>0$ and bound $V+V'$ by $(5-\ell)(6-a-a')/(10D_0)$. Otherwise they bound it by zero. Use zero for lists of size five. Thus the endpoint sum is at most twice the unconditional second-round contribution. With
$$
 W(S)=\sum_{L\in S}\left(\frac{|L|}{5}-\frac12+
       \sum_{i\in L} V(|L|,a_i,z_i)\right)
$$
twice the expected packing size is at least $e+\sum_S W(S)$. The two half-unit deductions per edge cancel the extra $e$.

Input S at one fixed qualifying non-tight star guarantees a chance to add a triple using a free edge of $Q$. No pair of colours has been used. Take $g=1$ through $p=12$ if a non-tight star exists, $g=1/2$ at $p=13,14$ if one has a doubleton, and zero otherwise. The second round fills only a subset of failed slots, exactly as S requires. Therefore
$$
 \sum_S W(S)\le2p-e-2g\le9-2g .
$$

### I.6. Summing the certificate

The [17 cases](paper.tex#L551-L623) take $q=p$ up to 17. Above this take $q=18$ at $e=27$ and $q=19$ otherwise. Here $e\ge2p-9$ forces respectively $p=18$ or $e\ge28$. The other indices flag the soft triangle and the bonus. The lower bound $h$ for $2e$ is $4q-18$, except $28$ at $q=11,g=0$ and $56$ at $q=19$. The exclusions use exactly S, R and I.4.

In each case add the corrections of [the local inequality](paper.tex#L572-L616) to $W(S)$.

* The signed soft correction sums to at most zero. A positive end has at least two soft colours on the slot, so the other has none by R. The medium corrections work identically using I.4 where the multiplier is nonzero. Below the specified degree the sign is already negative.
* The soft indicators cost in total at most $\beta_3 K_3+\beta_4 K_4$ by I.4. The defect term $-\omega(4-d)$ occurs only at $e=27$, where the sum of deficiencies is nonnegative and congruent to $-54$ modulo four, hence at least two.

The corrected sum is thus at most $A=9-2g+\beta_3K_3+\beta_4K_4-2\omega$. The integer checks give $A>0$ and every retained local value strictly above $dA/h$. Summing gives strictly more than $A$ because $\sum d=2e\ge h$. This proves Theorem 1 subject to the stated inputs. The [two implementations](paper.tex#L626-L650) check 4,232 endpoint inequalities and 1,660 local inequalities. The nonadjacent replay alone addresses only part of R.

## II. Four points leaving a packing

Let $F$ consist of **all** tetrahedra in a triple system $H$. Suppose those avoiding four centres $X$ have mutually disjoint sets of faces. Take a counterexample to $\tau(F)\le3\nu(F)$ minimizing $|H|$. Every triple of $H$ is used. Deleting triples preserves the hypothesis.

### II.1. Two links and their local requirements

In a pair link $G_{ab}$, edge $cd$ represents $abcd\in F$. Suppose a nonempty matching $J$ admits at most $|J|$ vertices covering all other edges incident to its ends. This graph payment would buy $acd,bcd$ for each matched edge and $abz$ for each paid vertex. These at most $3|J|$ faces cover the selections and their contacts. The remaining packing extends by the selections, contradicting minimality. Similarly in the triple link $T$ of any active point $v$, cover $T\setminus M$ with pairs extended by $v$ and pay the opposite triples of $M$ itself. Thus [minimality and N9, D10](paper.tex#L677-L707) give
$$
 p=\nu(T)\ge11,\qquad \tau(T)\ge2p+1.
$$

Here is the precise local information from [Lemmas 6–7](paper.tex#L709-L833) and [Lemma 8](paper.tex#L835-L952). For exterior $ab$ the active centres in its link are $X_{ab}=\{i:abi\in H\}$, of size $h$. Write $Q$ for the edges between centres. The exterior edges form a matching of size $s$ by hypothesis, with $u$ other exterior vertices. Each exterior vertex has a list of its centre neighbours.

* We have $s+u<h\le4$. Indeed match the $u$ independent vertices into the centres by expansion and take the $s$ edges. Otherwise all centres could be paid. The graph has order at least five and minimum degrees at least three and four at orders five and six. Together with the matching bound this forces $h\ge3$, with $h=3$ only for $(s,u)=(0,2),(1,0),(2,0)$. In particular $(1,1,3)$ would require degree four at a vertex seeing at most three centres. At $h=4$ the additional exclusion is $(1,2,4)$, treated [by matching the four exterior vertices](paper.tex#L778-L807).
* For each exterior triple $abc$ of $H$ the list of colours completing it to a tetrahedron is $X_{ab}\cap X_{ac}\cap X_{bc}$. This is where fullness matters. Off exterior tetrahedra the list has size at least three. Indeed each pair has an additional vertex, so either every palette is full or a link has type $(0,2,3)$, where the additional vertex sees all three centres. On exterior tetrahedra the size is at least two. A smaller intersection requires three palettes of size three. The exterior neighbour then sees at least two centres by the order-five degree bound or the independent-triple assertion of Lemma 6 in order seven. Two full palettes always give size at least three.
* For $s\ge2$, $Q$ has no two disjoint edges and is empty if $h=3$ or $s+u=3$. The exterior matching together with two disjoint internal edges would allow paying all centres. One internal edge suffices when $s=h-1$. In type $(2,1,4)$ the additional list has size at least three, so one could also match its vertex outside that internal edge.
* For $s\le1$ or type $(2,0,4)$ there are at least two pairs in $Q$. At the ends of an exterior edge the lists have union of size at least three when $s=1$ or $(s,u)=(2,0)$. In types $(1,1,4),(2,0,4)$ at those ends, and $(0,3,4)$ at any two exterior vertices, at least two distinct pairs in $Q$ can be reserved. Reserving means choosing distinct list colours avoiding both points of the pair.

**A short way to check the case splits.** In any candidate graph and for a nonempty paid vertex set $C$, let $I$ be the isolates of $G-C$ and $a$ its number of single-edge components. The maximum size of a matching whose outside contacts are paid by $C$ is exactly
$$
 a+\nu_{\rm match}(G[C\cup I]).
$$
An unpaid matched vertex can have no unpaid neighbour except its partner. Conversely take those single edges and a maximum matching on $C\cup I$. Thus a value at least $|C|$ excludes the graph. An empty payment can be padded to size one.

This gives a direct alternative check on the local claims. For orders two through six test all graphs without isolates violating the stated order or degree bounds. For $(1,2,4)$ fix its exterior edge and vary all centre pairs and all exterior-to-centre incidences. Use the same test. For the last bullet fix the $s$ exterior edges, vary the same incidences, enforce the degree and list lower bounds already proved, and test any graph violating a conclusion. These cases have at most eight vertices. A pair can be reserved exactly when its removal leaves both lists nonempty with union of size at least two. The written case splits in Lemmas 6–8 suffice independently.

### II.2. Projecting at one exterior point

Let $B$ be the graph of exterior pairs in at least two exterior tetrahedra. Put $P_v=\{ij\subseteq X:vij\in H\}$ and $q_v=|P_v|$. On $vy\in B$, the intersection $P_v\cap P_y$ has size at most three. With four active centres it is $Q$, with no disjoint edges. With three it can use only pairs through the inactive centre. Hence $q_v+q_y\le9$, or at most six when $s+u=3$ since then $h=4,Q=\varnothing$.

Choose $v$ minimizing $q_v$ over endpoints of $B$ if possible, otherwise any active exterior point. Write $q=q_v$. In its link $T$ form $D$ from exterior pairs. Wholly exterior triples give $f$ edge-disjoint triangles. The $e_0$ remaining edges are singles. Thus
$$
 e=3f+e_0,\qquad 2p+1\le\tau(T)\le e+q,\qquad e\ge23-q.
$$
The cover uses $E(D)$ and $P_v$. We have $q\le6$, or $q\le4$ if $B$ is nonempty. Call triangles and singles rows. They share at most one point. At $y$ the parameters of $G_{vy}$ count $s$ triangles and $u$ singles. A proper partial list colouring gives packed triples, one per coloured edge, and one may add every triangle with no coloured side.

Vertices of degrees five and six have types $(2,1,4),(3,0,4)$. If any exist then $q\le3$. For their counts $n_5,n_6$, retain vertices preceding all their neighbours in a random order on these vertices. At each retained vertex replace its incident edge payments by four centre payments. The retained set is independent, so each triangle keeps a paid edge. The expected saving gives an integer [cover saving](paper.tex#L993-L1008)
$$
 g\ge n_5/6+2n_6/7,\qquad \tau(T)\le e+q-g .
$$

### II.3. A cut with few deletions

Take a maximum cut of the row intersection graph, minimizing the number of rows with three neighbours in their own part. Every row has at most half its neighbours inside. A **high** row with three inside is a triangle of total degree six. Each point lies in three rows, so each side list has size at least three by the two-full-palettes observation. Other rows are low.

A critical high row meets an internal high neighbour at each point. Moving it across preserves the cut, keeps it high and lowers all three internal neighbours. By the tie-break all three opposite neighbours must become high. They were low triangles of total degree six. Hence each point on a critical row lies on two high triangles and one opposite low triangle.

Write $R$ for the number of critical rows, $\sigma$ for their point-union size and $N$ for the number of high rows in their internal closed neighbourhoods. Each opposite low triangle has four crossing neighbours so plays this role at most twice. Counting incidences as in [Lemma 9](paper.tex#L1035-L1054) gives
$$
 3R\le2\sigma,\quad \sigma\le n_6,\quad R\le N,\quad
 3N+3\sigma/2\le2n_5+3n_6 .
$$

Here is an elementary substitute for the transversal estimate, proving just the strict inequality needed below. Hit the $R$ four-element neighbourhoods greedily, always choosing a row hitting the most unhit neighbourhoods. Write $t_i$ for the number of choices hitting $i$ new neighbourhoods. No row belongs to more than four. Before the degree-one choices, the $t_1$ remaining sets are disjoint. Before the choices of degree at most two, the $t_1+2t_2$ remaining sets have maximum degree two. Already chosen rows are unavailable to remaining sets. Thus
$$
\begin{aligned}
 4t_1+t_2+t_3+t_4&\le N,\\
 2t_1+4t_2+t_3+t_4&\le N,\\
 t_1+2t_2+3t_3+4t_4&= R.
\end{aligned}
$$
Weight these by $5,3,9$. The coefficients become $35,35,35,44$. Delete the $b=\sum t_i$ chosen rows. Then
$$
 35b\le8N+9R\le16n_5/3+8n_6+2\sigma
 \le16n_5/3+10n_6 .
$$
If $n_5+n_6>0$ this gives $b<n_5/6+2n_6/7$. Equality in the only borderline case would require $n_5=0$, $\sigma=n_6>0$ and $R=2\sigma/3$, whereas $N\le n_6/2$. Recompute degrees without moving rows. No new high row appears. A row still high keeps all three internal neighbours, so a critical row now would already have been critical and its neighbourhood would have escaped deletion.

### II.4. Two packings and the spare path

In each part we need every single and two sides per triangle properly coloured. The following explains the [completion argument](paper.tex#L1071-L1177), including why one low path can be prescribed separately.

1. At a triple contact a low triangle offers its two incident lists combined, a single its list, and a high triangle the side to its private point. The high triangle has only one more contact. Any two offers have union of size at least three. Otherwise the two low triangles give two exterior matching edges paid by those same two colours. Hall gives distinct choices. Complete the low triangle on its private side. A high triangle leaves a terminal edge from its private point to the other contact with at least two choices.
2. All further contacts are double. Route each remaining low triangle through a private middle point. With singles and terminal edges this gives low paths and cycles with lists of size at least two. Odd cycles contain a single with three choices, since terminal edges cannot lie on cycles and low triangles contribute two sides. Leave a long list to the end. With only pairs, alternate on an even constant-list cycle, or start with a colour absent from the last list across a change. Paths permit one forbidden colour at a chosen end.
3. Each remaining high triangle has three distinct contacts and at least one with a low path, possibly a terminal edge from step 1. Otherwise it would still be critical. High components are isolated triangles, paths or cycles. For an isolated high triangle the low colours at its points remove at most two colours per side. Failure to colour two sides requires all surviving lists to be the same singleton. Each original list then consists of that survivor and the two distinct forbidden colours at its ends. The three forbidden colours are distinct and each is missing from its opposite list. This specifies at most one bad pattern.
4. At an end triangle of a high path let the two low contacts forbid $i,j$ and let $A$ be the list between them, $B,C$ the two lists towards the high contact. Use distinct colours from $A\setminus\{i,j\}$ and $(B\setminus\{i\})\cup(C\setminus\{j\})$. The outgoing choice is forced only when the first set is $\{k\}$ and the second $\{k,l\}$. Then $A=ijk,B=ikl,C=jkl$, again specifying at most one bad pattern. Prevent it at one end. Start at the other, routing each interior triangle through its low contact with at least two choices per side. Two outgoing options at the last end suffice. A high cycle gives an even cycle by the same routing.
5. Request one low path per isolated high triangle or nontrivial high path. They offer three or four incidences respectively. A low path supplies at most two. Even after reserving **one** low path elsewhere, $r$ requests see at least $\lceil(3r-2)/2\rceil\ge r$ paths. Hall assigns distinct paths. Start each assigned path at the requested incidence, avoiding one colour to break the bad pattern. Then complete the high rows.

In each part include every triangle outside that retained part, including all discarded triangles, as whole triples. Each packing has size $f$ plus the number of rows retained in its part. Together they give $2p\ge e-b$.

### II.5. When degree five or six occurs

Now $b<g$ and $q\le3$. At $q=0$ we are done. Otherwise two additions in total give $2p\ge e-b+2\ge e-g+3\ge\tau(T)$, impossible.

A triple of $T$ entirely in $X$ goes into both packings. Otherwise each $ij\in P_v$ occurs in triples $yij$ for at least two exterior $y$, by minimum degree at $j$ in $G_{vi}$. Every such support $y$ offers at least two pairs in $Q_y$ by II.1. If every support is free of retained rows in some part, choose two supports and different pairs, using a free part at each.

For a support used in both parts reserve a pair at it in **each** part independently. The [three cases](paper.tex#L1209-L1258) exhaust the possibilities because $Q_y\ne\varnothing$.

* For one single edge avoid the colour common to every pair if it exists. The single is an end edge of a low path unless there is a triple contact at its other end. For two singles or one triangle, the reservation property gives two distinct ordered colour prescriptions on consecutive edges. For the triangle use $y$ as private middle point. The triangle is low since $y$ lies on only two rows in total.
* At a triple contact elsewhere on the prescribed row fix its colour first. The other offers still admit distinct choices by step 1. Otherwise at most one low path or cycle is affected. Extend outwards on a path, using the spare path in step 5.
* On a cycle leave a remaining long list to the end. If all remaining lists are the same pair, their number is even because the other low triangles contribute two and singles have longer lists. The two prescribed colours differ, so one alternation works. If consecutive pairs differ, at most one ordered prescription can fail. Failure requires forcing all the way along the remaining path. At the first change of pair at most one of the two possible initial blocking colours continues forcing. Once two colours are possible every colour of the next list is possible. Only one final colour blocks a fully forced path. Thus one prescription succeeds.

### II.6. When all degrees are at most four

Each triangle has at most three neighbours, hence at most one internal neighbour. Let $j\le f/2$ count internal pairs of touching triangles. Each pair is isolated and colours five sides. Colour one triangle fully by Hall using the incident union bound. The other has a new colour at the contact and can also colour its opposite side. Each other triangle can be fully coloured with at most one restriction on a touching single. Indeed removing its colour from both incident lists can violate Hall only by shrinking the total union to the opposite pair. This requires the unique outside colour. A single with $k$ such restrictions has at most $2-k$ other single neighbours and a list of size at least three. Greedy choice suffices. Thus $2p\ge e+f-j$.

At the meeting point of a paired component, three active centres save a cover unit by replacing four edge payments. Four active centres give an extra triple in the opposite packing. Such points are independent in $D$, since no single meets one and no triangle contains two. Use up to two, with distinct pairs if both additions use the same part. Hence [the comparison](paper.tex#L1292-L1305) gives
$$
 2p-\tau(T)\ge f-j+\min(j,2)-q .
$$
For $B\ne\varnothing$ this suffices at $f\ge4$.

**[Fewer triangles with $B\ne\varnothing$](paper.tex#L1308-L1341).** Here $e\ge19$. Properly four-colour the singles by Vizing and randomly permute the names. Each survives with probability at least $3/4$. Including all exceptional triples gives $2p-e\ge e_0/2-f$, sufficient for $f\le2$. At $f=3$ we have $e_0\ge10$ and two triangles meet at a point $y$ with no singles. Improve one of these triangles from one to at least two triples in expectation.

Fix a legal full colouring before the at most two blocks at the other points. Fill missing blocks artificially for this lower bound on full success. Equal blocks work at least when both use the fourth colour. Distinct blocks have two different allowed pairs, giving at least three ordered choices out of twelve. Thus full success has probability at least $1/4$. Failure to get two sides has probability at most $1/12$. With at most one actual block an untouched side keeps two choices. With two, the opposite list has size at least three by the two full palettes there. All lists retain a choice. To fail they must be a common singleton. The two lists at $y$ must then be distinct pairs meeting at that singleton, determining one ordered pair of distinct block colours. The whole triangle always gives one triple. The expected return is at least $2+1/4-1/12$, so $2p-e\ge e_0/2-f+2\ge4$.

**[No repeated exterior pair](paper.tex#L1343-L1377).** If $B$ is empty the triangles are vertex-disjoint. Contract them in the singles graph. The loopless subcubic multigraph admits four edge colours. Apply Vizing in the simple case, handle a triple edge as its own component and reinsert a removed double edge avoiding at most two forbidden colours.

Permute the names. Complete the blocks at a triangle's vertices to three distinct colours $c_i$ before permutation, leaving a fourth $z$. On each opposite side use $c_i$ if listed. Use $z$ once on a failed side accepting it, if possible. Each triangle returns at least two coloured sides in expectation. The first choices give the sum of list sizes divided by four. At sum seven a doubleton already gives a rescue event of probability $1/3$. At six the three pairs are distinct. Two such events are disjoint for disjoint lists and otherwise intersect with probability $(1/4)(3/6)=1/8$, so their union has probability at least $13/24$.

Consequently $p\ge3e_0/4+2f\ge2e/3$. But $2p+1\le e+6\le3p/2+6$ would imply $p\le10$. This final contradiction proves Theorem 5. Removing a minimum cover destroys all tetrahedra, and a maximum packing with the remaining edges as singles uses $|H|-3\nu(F)$ pieces, giving the stated decomposition bound.

This note follows Javi Lopez's paper with assistance from OpenAI Codex. The [formal checks](README.md) cover individual implications. The full deductions above are written arguments.
