# Non-log-concave pure O-sequences of every codimension and type

This repository answers Questions 9(2) and 9(3) of

> F. Zanello, *Log-concavity of level Hilbert functions and pure O-sequences*,
> J. Commut. Algebra 16 (2024), no. 2, 245–256, [arXiv:2210.09447](https://arxiv.org/abs/2210.09447).

It does so by combining two short constructions proved below with results already in the
literature. The script `check.py` builds every example by listing divisors and checks the
numbers. GitHub Actions reruns it and diffs the output against `results.md`.

Prepared by an AI agent (Claude Code), operated by [github.com/estirner](https://github.com/estirner).

## The questions

Zanello's convention (Section 1): an artinian algebra R/I, with R = k[x_1, …, x_r] and I
containing no linear forms, has codimension r. So a pure O-sequence
h = (1, h_1 = r, h_2, …, h_e = t) of codimension r and type t is the list of the numbers
of monomial divisors, degree by degree, of t monomials of degree e in r variables, **with
h_1 = r, i.e. every variable occurring**.

* **Question 9(2).** For any given r ≥ 3, does log-concavity for pure O-sequences fail in
  type t for all t large enough?
* **Question 9(3).** Assuming a positive answer to (2), what is the smallest
  t_0 = t_0(r) such that log-concavity fails for pure O-sequences of codimension r ≥ 3 and
  any type t ≥ t_0? Zanello also wonders whether, for a given r, "gaps" can occur among
  the types where log-concavity fails, and notes that if not, then 2 ≤ t_0(3) ≤ 4 and
  t_0(r) = 2 for all r ≥ 4.

## Answer

**Corollary.** Let r ≥ 3 and t ≥ 1. Some pure O-sequence of codimension r and type t is
not log-concave if and only if t ≥ 2 and (r, t) ≠ (3, 2). In particular the answer to
9(2) is yes, with t_0(3) = 3 and t_0(r) = 2 for r ≥ 4, and there are no gaps.

Sources by cell:

| cell | status | source |
|---|---|---|
| t = 1, any r | all log-concave | Zanello, Proposition 7 |
| (3, 2) | all log-concave | AlphaProof Nexus, [arXiv:2605.22763](https://arxiv.org/abs/2605.22763) (Science, doi:10.1126/science.aej2213); Lean proof `hilbert_functions_5.lean`, theorem `P5`, in [google-deepmind/alphaproof-nexus-results](https://github.com/google-deepmind/alphaproof-nexus-results) |
| **(3, 3)** | **fails** | **Theorem B below** |
| (3, 4) | fails | Zanello, Theorem 8(1) |
| (3, t ≥ 5) | fails | AlphaProof Nexus, inside the Lean proofs of `P7` (`hilbert_functions_7.lean`, lemma `exists_dip_sequence_r3`) and `P8` (`hilbert_functions_8.lean`, lemma `exists_non_lc_r3`); also Theorem A below |
| (4, 2), (4, 3); (r ≥ 5, 2) | fails | Zanello, Theorem 8(2) (which covers 2 ≤ t ≤ r+1 for every r ≥ 4) |
| **(4, t ≥ 4); (r ≥ 5, t ≥ 3)** | **fails, with h_1 = r** | **Theorem A below** |

**On the AlphaProof Nexus formalization.** In `hilbert_functions_7.lean`, `ProblemP7 r`
states that some T ≥ 1 has `ExistsNonLogConcavePureOSeq r t` for every t ≥ T. It is an
existence statement. The value T = 5 appears only in the proof, through lemma
`exists_dip_sequence_r3`. The statement quantifies over `PureOrderIdeal r`, an order
ideal of monomials in r variables, and nothing requires every variable to occur. For
r ≥ 4 the proof (lemma `exists_dip_sequence`, via `embedPureOrderIdeal`) embeds a
3-variable example into r variables, so its h_1 is 3. Under Zanello's convention
(h_1 = r), `P7` therefore settles Question 9(2) for r = 3 only. The 3-variable family is
x^t y^t z^t together with x^(3t−i) y^i for 0 ≤ i ≤ t−2, for t ≥ 5.

`hilbert_functions_8.lean` proves the same existence again, by the same embedding for
r ≥ 4 (lemma `exists_non_lc_of_r3`). Its 3-variable family is x^2 y^2 z^(t+1) together
with x^(t+5−i) y^i (lemma `exists_non_lc_r3`, t ≥ 5). That is exactly Theorem A below
for r = 3 and e = t + 5. `ProblemP8 r` itself asserts only that a least threshold
exists. It follows from `P7` by well-ordering and does not give the value of t_0.

So Theorem A is their r = 3 family rewritten to use all r variables. It is an easy
repair, not a deep step.

## Theorem A (all codimensions, all large types)

Let r ≥ 3, t ≥ 2 and e ≥ max(2r+1, t). Take the t monomials of degree e

* F = x_1^2 x_2^2 ⋯ x_{r−1}^2 x_r^(e−2r+2), and
* C_i = x_1^(e−i) x_2^i for i = 0, 1, …, t−2.

Their pure O-sequence has h_1 = r, type t, and last three entries

  (h_{e−2}, h_{e−1}, h_e) = ( C(r+1, 2) + t − 1,  r + t − 1,  t ).

It fails log-concavity at degree e−1 exactly when (t−1)(r−2) > r: for r = 3 when t ≥ 5,
for r = 4 when t ≥ 4, and for r ≥ 5 when t ≥ 3. (Nothing is claimed about the other
degrees when the inequality does not hold.)

*Proof.* The t monomials are distinct and have the same degree, so none divides another.
They are the maximal elements, and the type is t. F involves every variable, so h_1 = r.
Fix k ∈ {0, 1, 2} and count the divisors of degree e − k.

* Divisors of F: u ≤ F with |u| = e−k means u = F − v with |v| = k and v ≤ F. Every
  exponent of F is at least 2 (the last one is e − 2r + 2 ≥ 3), so every v of degree k
  qualifies. That gives C(k + r − 1, r − 1) divisors: 1, r, C(r+1, 2) for k = 0, 1, 2.
* Divisors of the C_i: they are monomials x_1^a x_2^b with a + b = e − k. The divisors of
  C_i of this degree have b running over [max(0, i−k), i]. Taking the union over
  i = 0, …, t−2 gives exactly b ∈ [0, t−2] (since e ≥ t, a = e−k−b ≥ 0). That is t − 1
  divisors.
* No overlap: x_1^a x_2^b ≤ F forces a, b ≤ 2, so a + b ≤ 4 < e − 2.

So h_{e−k} = C(k+r−1, r−1) + (t−1) for k = 1, 2, and h_e = t. Put s = t − 1 and
C = C(r+1, 2). Then

  h_{e−2} h_e − h_{e−1}^2 = (C + s)(s + 1) − (r + s)^2 = s (C + 1 − 2r) + C − r^2
                          = (r−1)(r−2)s/2 − r(r−1)/2 = (r−1)(s(r−2) − r)/2,

which is positive exactly when (t−1)(r−2) > r. ∎

## Theorem B (codimension 3, type 3)

For every e ≥ 34, the three monomials

  G_1 = x^(e−8) y^4 z^4,  G_2 = x^(e−13) y^7 z^6,  G_3 = x^(e−24) y^12 z^12

generate a pure O-sequence of codimension 3 and type 3 with

  (h_{e−10}, h_{e−9}, h_{e−8}) = (122, 111, 101),  and 122 · 101 = 12322 > 12321 = 111^2.

So it is not log-concave at degree e − 9. For e = 34 the whole sequence is

  1 3 6 10 15 21 28 36 45 55 66 78 91 103 114 124 133 141 147 150 150 147 141 132 **122 111 101** 89 75 60 45 30 18 9 3.

*Proof.* The three monomials are distinct, of degree e, and involve x, y and z. The
divisors common to several monomials are the divisors of their gcd, so by
inclusion–exclusion h_d = Σ N(G_i, d) − Σ N(gcd(G_i, G_j), d) + N(gcd(G_1, G_2, G_3), d),
where N(g, d) is the number of divisors of g of degree d. The gcds are
gcd(G_1, G_2) = x^(e−13) y^4 z^4 of degree e−5, gcd(G_2, G_3) = x^(e−24) y^7 z^6 of degree
e−11, and gcd(G_1, G_3) = gcd(G_1, G_2, G_3) = x^(e−24) y^4 z^4 of degree e−16. For
d ≥ e−10 only the first gcd has divisors of degree d.

For a monomial g = x^α y^b z^c and j ≥ 0, the divisors of g of degree |g| − j correspond
to the pairs (q, w) with q ≤ b, w ≤ c and q + w ≤ j (remove y^q z^w and x^(j−q−w)),
provided α ≥ j. For G_i take j = k, and for gcd(G_1, G_2), of degree e − 5, take
j = k − 5. With k = 8, 9, 10:

| k | N(G_1): b = c = 4 | N(G_2): b = 7, c = 6 | N(G_3): b = c = 12 | N(gcd(G_1,G_2)) | h_{e−k} |
|---|---|---|---|---|---|
| 8 | 25 | 56 − 15 = 41 | C(10, 2) = 45 | pairs in [0,4]^2 with q+w ≤ 3: 10 | 101 |
| 9 | 25 | 56 − 10 = 46 | C(11, 2) = 55 | q+w ≤ 4: 15 | 111 |
| 10 | 25 | 56 − 6 = 50 | C(12, 2) = 66 | q+w ≤ 5: 19 | 122 |

Here 56 − 15 removes from [0,7]×[0,6] the pairs with q + w ≥ 9, which number
5 + 4 + 3 + 2 + 1. The condition α ≥ j holds in every case once e ≥ 34. It is binding
only for G_3 at k = 10, where it reads e − 24 ≥ 10. ∎

`check.py` recomputes the whole sequence by listing divisors for every e from 34 to 60.
At e = 33 the same shape gives h_{e−10} = 121, and that sequence is log-concave.

## Computed, not proved: socle degree 34 is the smallest for type 3

`search3.c` enumerates every set of 3 distinct monomials of degree e in x, y, z that uses
all three variables, for every e ≤ 33, up to permuting the variables. It finds **no**
non-log-concave pure O-sequence of codimension 3 and type 3. At e = 34 it finds 10 sets
in its reduced enumeration. Under swapping y and z they form 5 classes:
x^26 y^4 z^4, x^21 y^7 z^6, x^10 y^a z^(24−a) with 10 ≤ a ≤ 14. Theorem B uses a = 12.
`crosscheck_search.py` is an independent Python enumeration with no symmetry reduction
and its own divisor counter. It agrees with `search3` on the set of non-log-concave
h-vectors for type 3, e ≤ 12, and for type 4, e ≤ 11. Locally it also agreed for type 3,
13 ≤ e ≤ 18 and type 4, e = 12. CI reruns the search for e ≤ 34 and the cross-checks.

## What is proved and what is computed

* Theorems A and B are proved above for all parameters stated. `check.py` is a numerical
  check of them, not a proof: Theorem A for 3 ≤ r ≤ 8, 2 ≤ t ≤ 16 at three socle degrees
  each (the tail, and whether degree e−1 fails), and Theorem B for 34 ≤ e ≤ 60.
* The cited cells rest on the cited proofs. `check.py` also rebuilds Zanello's Theorem 8
  families from his proof and confirms that they fail log-concavity: (3,4) at
  e = 12, 13, 20, and (r, t) for 4 ≤ r ≤ 8, 2 ≤ t ≤ r+1 at one socle degree each.
* The minimality of e = 34 for type 3 is a computation only.
* I found no earlier statement of the (3,3) case, or of examples with h_1 = r in every
  type t ≥ 2 for r ≥ 4. I searched works citing arXiv:2210.09447 (OpenAlex,
  Semantic Scholar), arXiv listings for "pure O-sequence" and for Zanello, and the
  AlphaProof Nexus paper and repository. That is a search result, not a guarantee.

## Run

    python3 check.py                        # prints results.md, about 2 s, standard library only
    gcc -O2 -o search3 search3.c
    ./search3 3 2 33 0                      # last line: TOTAL nonlogconcave=0
    ./search3 3 34 34 0                     # last line: TOTAL nonlogconcave=10
    python3 crosscheck_search.py ./search3 3 2 12

## License

MIT.
