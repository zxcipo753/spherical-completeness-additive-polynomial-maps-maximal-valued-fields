# Additive polynomial images over maximal and extremal valued fields

Peiwei Wu and Qian Peng  
December 28, 2026; expanded December 30, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [Manuscript source](main.tex) · [Repository](https://github.com/zxcipo753/spherical-completeness-additive-polynomial-maps-maximal-valued-fields)

[Zenodo archive](https://doi.org/10.5281/zenodo.25704514) · [Lean 4 companion](https://github.com/zxcipo753/spherical-completeness-additive-polynomial-maps-maximal-valued-fields/releases/download/v2.0.1/ValuedImages-lean4-e2e-v201.tar.gz)

The [initial paper](https://doi.org/10.5281/zenodo.25704515) treated maximal fields. The [expanded paper](https://doi.org/10.5281/zenodo.25780540) added the extremal-field theorem, the optimal slope and the last failing precision. This release supplies formal proofs of all the numbered results in Section 5 and updates the account of the formalization. The mathematical statements and proofs in the paper are unchanged.

## Theorem A

Let $K$ be any maximal valued field, let $n,m$ be positive integers, and let $P:K^n \to K^m$ be an additive polynomial map. With $v_{\min}(y)=\min_i v(y_i)$, the image $P(K^n)$ is spherically complete. For every $b\in K^m$ the quantity $v_{\min}(b-P(x))$ attains its maximum on $K^n$. The valuation may have arbitrary rank. In characteristic $p>0$ the extension $K/K^p$ may have infinite degree.

The scalar case answers the additive part of [Kuhlmann's Open Problem 2](https://www.valth.eu/Probl.html), its [formulation for translates of additive polynomials](https://arxiv.org/abs/1003.5683), and the question following [van den Dries and Kuhlmann, Theorem 1](https://doi.org/10.4153/CMB-2002-007-5).

## Theorems B and C

**Theorem B.** Over an extremal valued field, every affine additive map has a best approximation to each target on any nonempty set defined by finitely many weak valuation lower bounds on affine additive polynomials. Infinite bounds give equations. For a scalar map on the whole field this removes the finite $p$-degree assumption in [Anscombe and Kuhlmann, Theorem 3.4](https://doi.org/10.1017/jsl.2016.6).

**Theorem C.** Let $K$ be a nontrivially valued henselian field of characteristic $p>0$ with separable completion. For a nonzero additive system $Q$, the least integer slope in the precision needed to correct an approximate zero is $p^e$. The exponent is the first stage at which the successive spaces of rows yield all the eventual linear parts. The upper bound holds on the whole field and the matching lower bound uses integral inputs. Corollary 5.2 determines the largest possible exponent for given column degree bounds, number of equations and $[K:K^p]$.

**Theorem 5.3.** For a nontrivially valued henselian field of characteristic $p>0$, the last output precision that can fail to admit a correction of value strictly greater than $\gamma$ is eventually $p^e\gamma+\kappa$ for every nonzero additive system if and only if all finite purely inseparable extensions are defectless.

## Reading the paper

Example 1.1 shows why approximating the outputs separately can fail. Sections 2–4 prove simultaneous realization for bounded heights in any fixed finite tuple and construct the required local retraction. Section 5 treats bounded preimages, exact corrections, the sharp degree bound and the exact threshold. Section 6 gives examples delimiting the hypotheses.

## Lean 4 formalization

The release asset `ValuedImages-lean4-e2e-v201.tar.gz` contains proofs of all thirteen numbered results and Example 1.1. The numbered results are Theorems A, B, C, 2.1, 2.2 and 5.3, Corollaries 2.3 and 5.2, and Lemmas 3.1–3.4 and 5.1. The main declarations for the constrained optimum, degree bound and exact threshold are `ValuedImages.theoremB`, `ValuedImages.polynomial_profile` and `ValuedImages.polynomial_threshold`.

The proofs use multiplicative valuations, with zero for infinite additive precision. Where surjectivity is required, the codomain is the value group with zero adjoined. Theorem 2.1 assumes an elementary extension. Lemma 5.1 and Theorem C take a complete extension preserving independence over the field of powers, for which the separable completion suffices. Theorems C and 5.3 use multivariate simple-root lifting for henselianity. Theorem 5.3 needs no separability assumption. The unnumbered variants, the alternative Hensel argument in Section 4, the boundary discussion in Section 6 and the finite computations are outside the stated Lean coverage.

Extract the archive into an empty directory. Its `SCOPE.md` and `verification.json` refer to the expanded paper used in the recorded builds. The offline checker recognizes both that source and the present revision. From the extracted directory run

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB -W error check_scope.py
```

To compare the paper as well, add `--source /path/to/main.tex` with `verify.py` beside it. The checker also looks for a sibling `upstream` directory by default. It checks the recorded runs and traverses the exported declarations. The archive README explains how to reproduce the kernel checks separately.

## Reproduce the finite checks

Run the following command in this directory with Python 3.8 or later. The [verifier](verify.py) uses only the standard library, supplies all inputs in memory, and requires no network access or local modules.

```sh
python3 -B -W error verify.py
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

These finite comparisons are independent of the proofs. In particular they do not test the general slope formula or the recursive construction of Corollary 5.2 or the criterion of Theorem 5.3.

## Building the manuscript

The [source](main.tex) includes its bibliography. It can be typeset with Tectonic or with two passes of pdfLaTeX. No separate bibliography program is needed.

Use `shasum -a 256 -c SHA256SUMS.txt` in this directory to check the [manifest](SHA256SUMS.txt). The [citation file](CITATION.cff) lists the authors, corresponding author and repository.
