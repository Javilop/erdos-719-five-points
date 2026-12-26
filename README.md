# Point transversals and covers of tetrahedra

**Javi Lopez · 20 December 2026**

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Verification runs](https://github.com/Javilop/erdos-719-five-points/actions/workflows/check.yml) · [Erdős #719](https://www.erdosproblems.com/719)

Choose as many tetrahedra as possible without using any triple twice. If the maximum is *m*, can one hit all the tetrahedra with at most *3m* triples? This paper proves the bound under either of two conditions.

* Five points meet all tetrahedra.
* Four points meet all but a packing of tetrahedra. Among the missed tetrahedra no two share a triple.

Neither condition bounds the number of vertices or the packing size. Each condition can hold without the other in systems above the Turán number. These are **partial results** on the decomposition problem. The implication for Erdős–Sauer is in Section 1.

### Scope of the proofs

* **Theorem 1** works with any nonempty family of triples hit by five points. Some nonempty packing *M* with no repeated pair has the following property. At most *2|M|* pairs hit all triples outside *M* sharing a pair with a member of *M*. The written proof uses a finite enumeration and an integer certificate.
* **Corollaries 2 and 3** give a hereditary link criterion for arbitrary four-sets and the face-cover inequality for arbitrary families of *k*-sets, *k* ≥ 4, with a point transversal of size at most five.
* **Theorem 5** concerns the full tetrahedron family of a triple system. It uses a cut of a graph of intersecting rows and a list-colouring argument. Its proof is independent of the five-colour enumeration.
* Both arguments use [the bound through nine](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf) and [the deletion result at ten](https://github.com/Javilop/erdos-719-twenty-one/blob/d1c9acaa57a057d07856ca05bff1587b2617641f/paper.pdf) as stated mathematical inputs. The earlier repositories contain the associated computations. The checks here concern this paper.

### Reproduce the finite part of Theorem 1

Use Python 3, a C++20 compiler and Node.js. The programs use only their standard libraries. From the repository root run

```sh
python3 -B verify.py
```

The driver accepts `CXX` and `CXXFLAGS`. It builds [the C++ checker](verify.cpp) in a temporary directory, reads [the certificate](certificate.txt), runs [the independent JavaScript implementation](five-any.js) with its own copy of the coefficients, and requires ten altered inputs to be rejected at the intended tests in C++.

Expected counts include 102,400 single-star tests, 6,017 survivors, 175 profiles, 4,232 endpoint inequalities and 1,660 strict profile inequalities. The minimum margin per unit of degree in the last test is 91/100,000. The programs use different symmetry reductions for nonadjacent pairs. Section 5.1 explains the counts. Neither program calls an optimiser.

A [separate verification guide](VERIFICATION-GUIDE-6tb3g3.md) checks Sections 2–6 line by line, explains why every case reaches the enumeration and the certificate, and records an independent rerun of the two-root tests.

### Nonadjacent roots in Section 3

For the additional [Python replay](ci/nonadjacent.py), use Python 3.10 or later with its standard library.

```sh
python3 -I -B ci/nonadjacent.py --stars
```

[The counting notes](NONADJACENT.md) explain why two quick tests send different numbers of pairs to the full search. Both give 14,820,060 nonadjacent pairs and 16,128 failed assignments with the required witnesses. This separate command is outside the workflow.

### Lean 4

[Why the second packing is covered](CHECKING.md) explains the two assignments in Section 3 and several steps in the written arguments. [Payments.lean](formal/Payments.lean) checks that the omission tests cover the second packing itself and every surviving triple touching it. It also proves the mask condition used in the search. [The test driver](ci/payments.py) checks 30,752 mask triples and four changed conditions. These checks are included in the command below.

[Two.lean](formal/Two.lean) encodes rows and labels by an arbitrary incidence relation. For triples use the relation “the pair belongs to the triple”. For four-sets use “the triple belongs to the four-set”.

* `FivePoints.twoSuccessive` proves Lemma 4, including extendibility and the obstruction in the residual family, assuming the small packing bound and the stated hypotheses.
* `FivePoints.leftoverResidue` and `FivePoints.byResidues` give the induction on the packing bound.
* `FivePoints.liftProjection` proves the local projection step given the incidence assumptions of Corollary 2.

These are structural lemmas. The Lean file does not certify the enumeration or the two main theorems. With Lean 4.33.1 on PATH, run

```sh
bash ci/formal.sh
```

This checks the exact axiom report, replays the module in a fresh kernel and checks that altered statements fail. It needs no Mathlib. The public workflow runs this and the two finite checks in separate jobs. To verify the file list use `sha256sum --check SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`. To compile the paper with Tectonic use `tectonic -X compile paper.tex`.

### Link lifting and expansion

The [Lean 4.36 link proof](formal-links/README.md) derives the strict list inequalities and double occurrence on tight stars in Section 2 directly from a triple family with a point transversal and no weak reduction. It is independent of the earlier Lean 4.33.1 proof. The [link checks](.github/workflows/links.yml) build from source, replay the kernel and test altered statements.

### Authorship and reuse

Javi Lopez used OpenAI Codex extensively for research, proof development, review, programming and writing. Code in [formal-links](formal-links/) is licensed under [Apache 2.0](formal-links/LICENSE-APACHE). The remaining original code is under [MIT](LICENSE). The article, explanatory material and certificate are under [CC BY 4.0](LICENSE-DATA) where applicable. Please identify the exact revision when citing a computational check.
