# Spherical completeness and best approximation for images of multivariable additive polynomial maps over maximal valued fields

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
December 28, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Theorem A

Let $K$ be any maximal valued field, let $n,m$ be positive integers, and let $P:K^n \to K^m$ be an additive polynomial map. With $v_{\min}(y)=\min_i v(y_i)$, the image $P(K^n)$ is spherically complete. For every $b\in K^m$ the quantity $v_{\min}(b-P(x))$ attains its maximum on $K^n$. The valuation may have arbitrary rank. In characteristic $p>0$ the extension $K/K^p$ may have infinite degree.

The scalar case answers the additive part of [Kuhlmann's Open Problem 2](https://www.valth.eu/Probl.html), its [formulation for translates of additive polynomials](https://arxiv.org/abs/1003.5683), and the question following [van den Dries and Kuhlmann, Theorem 1](https://doi.org/10.4153/CMB-2002-007-5).

## Reading the paper

Example 1.1 in the [manuscript](main.pdf) gives a map over $\mathbb F_2((t))$ in which both output coordinates are surjective, yet some target pairs cannot be attained. Section 2 reduces simultaneous approximation to a local retraction. Sections 3 and 4 construct it and explain how to handle bounds outside the original value group. Corollary 2.3 also allows equations and valuation lower bounds on a shared input tuple when the polynomial heights are uniformly bounded.

Section 5 distinguishes two questions about arbitrary polynomials. On the whole field the universal assertion fails, as the displayed counterexample shows. The general classification of extremal fields for inputs in the valuation ring remains open. So does first-order decidability of $\mathbb F_p((t))$ in the language of rings.

## Lean 4 formalization

The [companion archive](ValuedImages-lean4-v1.0.1.tar.xz) contains the Lean 4 sources, the compressed proof export and the verification records for all numbered results and Example 1.1. After extraction, see `SCOPE.md` for the statement map and `README.md` for the required tools. The proof of simultaneous realization uses a valued ultrapower. The finite checks below are separate.

## Reproduce the finite checks

Run the following command in this directory with Python 3.8 or later. The [verifier](verify.py) uses only the standard library, supplies all inputs in memory, and requires no network access or local modules.

```sh
python3 -I -B verify.py
```

A successful run exits with code 0 and ends with `PASS (finite checks only)`. Assertions must be enabled. The program rejects optimized mode.

| Computation | Scope of the comparison |
| --- | --- |
| Frobenius and separation | For 2,378 pairs of coefficient lists, compare the initial order with the order obtained after splitting the exponents modulo the prime and changing residue directions. |
| Weighted right inverses | For 67,543 distinct weighted two-row matrices, compare leading-coefficient separation with all two-column minors and the valuations of inverse entries. Of the 28,396 separated matrices, 21,124 have weights outside the base group. Another 36,424 have rank two but fail separation. |
| Correction equations | Check 98,304 coupled binary lifts, 63,958 odd-characteristic scalar lifts and 106,000 rectangular lifts. In the rectangular tests the reversed residual sign fails in 97,800 cases. |
| Fixed points | Count the semilinear fixed vectors for all 6,817 two-by-two matrices over the fields of four and nine elements. Check all strict contractions on the four binary residues modulo $t^2$. |
| Shared inputs | Enumerate 699,048 output pairs over binary truncations at precisions 1 through 9, counting the parameters $t$ and $t+t^2$ together. Compare the common-input condition and the best attainable precision with Example 1.1. |

Two auxiliary groups of tests exercise Laurent series arithmetic. For 114 systems of additive equations, the program implements rational functions over prime fields, splits dependent equations into Frobenius sections and eliminates leading-term dependencies. For 1,138 systems it compares a calculation in exponent classes with direct elimination on 21,859 finite matrices. It also checks 334 return cases and 68 changes of unit. These comparisons concern the listed inputs only.

The proof of Theorem A is independent of these tests. Finite computations do not establish elementarity, logical compactness, the existence of intersections for infinite nests, or a decision procedure for the Laurent field.

## Build and verify the files

The [LaTeX source](main.tex) contains the bibliography. To rebuild with pdfLaTeX while keeping the distributed copy intact, use a separate output directory.

```sh
mkdir -p ../rebuild
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../rebuild main.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../rebuild main.tex
```

Check the six distributed files listed in [the checksum manifest](SHA256SUMS.txt) with `shasum -a 256 -c SHA256SUMS.txt`. The manifest omits itself and the hidden deposit metadata. The [citation file](CITATION.cff) gives the preferred citation for the preprint.
