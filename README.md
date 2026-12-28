# Spherical completeness and best approximation for images of multivariable additive polynomial maps over maximal valued fields

Peiwei Wu and [Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author)

[Preprint v1.0.1](https://doi.org/10.5281/zenodo.25705752) · 28 December 2026 · [GitHub](https://github.com/zxcipo753/spherical-completeness-additive-polynomial-maps-maximal-valued-fields)

## Theorem A

Let $K$ be a maximal valued field and $P:K^n\to K^m$ an additive polynomial map, with $n,m\ge 1$. Every nest of relative closed balls in $P(K^n)$ has a common point in that image. For each target $b\in K^m$, some **common input** $x_0$ attains the best joint precision

$$
\min_i v(b_i-P_i(x_0))=\max_{x\in K^n}\min_i v(b_i-P_i(x)).
$$

Here $v$ is additive, with $v(0)=\infty$. The field can have any characteristic, valuation rank and residue field. In characteristic $p>0$, the degree $[K:K^p]$ can be infinite. The optimum may have several witnesses.

In the [Challenge](ValuedImagesChallenge.lean), `AdditivePoly` requires the identity $P_i(X+Y)=P_i(X)+P_i(Y)$ in the polynomial ring on **two disjoint blocks** of indeterminates (`I ⊕ I`). Checking additivity only on $K$-points can be weaker over a finite field. `polynomialMap` evaluates every coordinate at the same tuple.

Write $\nu$ for Lean's multiplicative valuation, with $\nu(0)=0$. In [`theoremA`](ValuedImages/Theorems.lean), `size` is the finite supremum of the coordinate values. For each $b$, the chosen $x_0$ **minimizes** this supremum over all inputs. Equivalently, for every $y$,

$$
\sup_i \nu(b_i-P_i(x_0))\le \sup_i \nu(b_i-P_i(y)).
$$

Thus zero error means exact agreement. A relative closed ball in $Y$ has center $a\in Y$ and consists of the $z\in Y$ with $\operatorname{size}(z-a)\le\nu(r)$ for some $r\in K$. A nest is totally ordered by inclusion. Lean allows the empty nest, which still requires a point in $Y$. The finite image theorems also allow empty index types. The empty input tuple is unique and the empty output has size zero.

## The scalar question and the joint problem

[Van den Dries and Kuhlmann, Theorem 1](https://doi.org/10.4153/CMB-2002-007-5) prove scalar optimal approximation over $\mathbb F_q((t))$ by local compactness. On page 72 they ask for the extension to every maximal valued field. The scalar case of Theorem A gives that extension. It also drops the [pseudo-directness hypothesis](https://doi.org/10.2307/2695043) used to control cancellation in sums of one-variable images. In positive characteristic, [Durhan, Theorem 1.2](https://doi.org/10.4171/149-1/10) treats perfect algebraically maximal fields and [Anscombe and Kuhlmann, Theorem 3.4](https://doi.org/10.1017/jsl.2016.6) treat extremal fields of finite degree over their $p$-th powers. These hypotheses differ from maximality.

The scalar spherical completeness assertion answers the additive part of [Kuhlmann's 1999 Open Problem 2](https://www.valth.eu/Probl.html). For every constant $c$, `translated_scalar` takes target $-c$ and minimizes $\nu(P(x)+c)$ on all of $K^n$. In additive notation this gives the maximum asked for in the first question of [Open Problem 2 in Kuhlmann's chapter](https://arxiv.org/abs/1003.5683) for $p$-polynomials in positive characteristic. Novelty and priority remain unassessed.

Valuation theorists studying cancellation can apply the result, for instance, to $K=k((t))$ with $k=\mathbb F_p(u_1,u_2,\ldots)$ on independent indeterminates. This complete discretely valued field is maximal, has infinite residue field and has $[K:K^p]=\infty$. Model theorists of valued fields can use Theorem 2.2 below to pass from finite solvability to a common tuple for a specified class of valuation inequalities.

### Example 1.1

Over $\mathbb F_2((t))$ consider

$$
(x,y,z)\longmapsto\bigl(x^2+ty^2,\ z^2+(t+t^2)y^2\bigr).
$$

Each coordinate is onto, as proved separately by `Binary.left_onto` and `Binary.right_onto` in the [library](ValuedImages/Example.lean). Separate solutions can use different values of $y$. A joint solution must use the same $y$. Their sum is $(x+z+ty)^2$. Splitting a series into even and odd powers gives the converse, so a pair $(a,d)$ occurs exactly when $a+d$ is a square (`Binary.joint_iff`).

Here `orderTop` is additive with value $\infty$ at zero. At $(0,t)$ the zero input attains precision one and every input has precision at most one (`Binary.origin_best`). Every nonsquare series has a least odd exponent $r\in\mathbb Z$ with nonzero coefficient (`Binary.first_odd`). If $r$ is that exponent for $a+d$, the point $(a,a+\operatorname{evenPart}(a+d))$ occurs and attains precision $r$. A better approximation would force a square to match the odd coefficient at $r$ (`Binary.odd_precision`).

The series are Hahn series with integer exponents and coefficients in $\mathbb F_2$. For every series $a$ and integer shift $s$, `Binary.sectionSeries_bdd` proves that the indices $n$ with $a_{2n+s}\ne 0$ are bounded below. This makes the reindexed coefficients a Laurent series. Squaring the section for $s=0$ gives `evenPart`.

## Maximality and simultaneous bounds

[`MaximalField`](ValuedImages/Immediate.lean) quantifies over embeddings $\iota:K\to E$ for which the restricted valuation induces the same comparisons on $K$ as $\nu$. An extension is immediate if every value in $E$ and every residue class of integral elements has a representative from $K$. Maximality requires every such immediate embedding to be onto. For `K : Type u`, the test binds the extension field and its value type as `(E Δ : Type u)`. The base value type is unrestricted.

The [library bridge](ValuedImages/Maximal.lean) proves `maximal_iff_spherical`. From the same-universe test, `MaximalField.spherical` derives spherical completeness using a valued ultrapower and a simple immediate extension. Conversely, `Spherical.no_proper_immediate` rules out proper immediate extensions with field and value types in arbitrary universes.

**Theorem 2.2.** Fix a positive finite tuple length and a common height bound $h\ge 0$. Let $p$ be the exponential characteristic, equal to one in characteristic zero. `Affine` is the $K$-linear span of $1$ and the functions $x_i^{p^j}$ for $0\le j\le h$. In characteristic zero these are affine linear functions. A condition has the form $\nu(g(x))\le\nu(r)$ or $\nu(g(x))<\nu(r)$ with $g$ in this span and $r\in K$. At $r=0$ the weak bound is an equation and the strict bound is impossible.

`simultaneous_realization` says that $K$ is maximal if and only if, for every such length and height, every family of conditions for which each finite subfamily has a solution in $K$ has a common solution in $K$. [`realization_iff`](ValuedImages/Images.lean) gives the equivalence with spherical completeness. The converse uses closed balls in one variable at height zero.

**Corollary 2.3.** Let $X$ be the **nonempty common solution set** of such a bounded-height family. Over a maximal field, `constrained_images` gives both conclusions of Theorem A for $c+P$ on $X$, for any constant vector $c$ and additive polynomial map $P$. Both the minimizing input and every competitor lie in $X$. Under spherical completeness, `constrained` gives the same conclusions for maps with each coordinate in `Affine` at a second common bound $k$, independent of $h$. An empty constraint family gives the full domain.

## Valued linear algebra and the proof in Lean

- **Lemma 3.1.** Over a maximal field, `cut_nests` gives a common point for nested sets $\{x:\nu(x-a)\in S\}$ where each $S$ is a lower set containing zero, even without an endpoint. `weighted_cut_nests` does so for finite products with size $\sup_i \nu(x_i)g_i$. Weights may lie outside the value image. A zero weight ignores its coordinate.
- **Lemma 3.2.** [`CompleteCuts`](ValuedImages/Balls.lean) requires every nest of nonempty round sets to intersect. A round set contains each closed ball centered at one member with radius given by the distance to another. Spherical completeness implies `CompleteCuts`. In a vector space with a definite, homogeneous ultrametric value, a separated finite family consists of nonzero vectors for which the value of each linear combination is the supremum of its term values. Given `CompleteCuts` on the field, [`Sep.extend`](ValuedImages/Basis.lean) retains the given vectors and extends them to a separated family spanning any finite-dimensional subspace containing them. `Sep.independent` proves linear independence from separation and the valued space laws alone.
- **Lemma 3.3.** Assume `CompleteCuts` and positive row and column weights $\beta_i,g_j$. If every row combination $\sum_i u_i A_i$ has weighted size equal to the $\beta$-weighted size of $u$, [`weighted_inverse`](ValuedImages/Extension.lean) gives $AB=1$ with $\nu(B_{ji})\beta_i\le g_j$.
- **Lemma 3.4.** Let $K$ be maximal of prime characteristic $p$. Assume the algebra map $K\to L$ is elementary for ring operations and the binary relation comparing values. The valuations $\nu,w$ must also agree on $K$ in a common ordered group with zero. `frobenius_separation` preserves separation over $K$ when each vector in a finite separated family in $L$ is raised to the $p$-th power. Under `CompleteCuts` in characteristic $p$, [`power_basis`](ValuedImages/Transfer.lean) writes any finite list $c_i\in K$ as $\sum_j a_{ij}^p d_j$. For all $u_j\in K$, each term $u_j^p d_j$ has value at most that of their sum. The proof transfers this inequality to $L$. The statement makes no separate independence claim for the $d_j$.

**Theorem 2.1.** In the same elementary extension, take finite-dimensional $K$-subspaces $1\in D\subseteq V\subseteq L$ with $z^p\in V$ for all $z\in D$. [`local_retraction`](ValuedImages/Elementary.lean) gives a $K$-linear functional $f:L\to K$ fixing $1$. Its restriction to $V$ gives the paper's map. The bound $\nu(f(z))\le w(z)$ holds on $V$ and $f(z^p)=f(z)^p$ holds on $D$.

Finite diagrams give [initial congruences](ValuedImages/Residue.lean) for values represented over $K$. An error with an unrepresented upper bound cannot attain that bound. [Interpolation on the powered family](ValuedImages/Retraction.lean) gives a strict contraction. A [minimal displacement ball](ValuedImages/Contraction.lean) yields the fixed point. The matrix right inverse is a separate consequence of interpolation.

**Descent.** Suppose $K$ is spherically complete. Fix a finite index type $I$, a height $h$, an ultrafilter $U$ on a set $T$ and any family of tuples $u_t\in K^I$ for $t\in T$. [`descend`](ValuedImages/Descent.lean) produces one tuple $x\in K^I$. For each affine test $g$ at that height, $\nu(g(x))\le\nu(g(u_t))$ holds on a set in $U$ that may depend on $g$. The proof uses a valued ultrapower and spans through heights $h$ and $h+1$. Applying descent to solutions of finite subfamilies proves realization. For constrained images, `image_limit` uses height $\max(h,k)$ and finite selections of balls or competitors. [Polynomial normal form](ValuedImages/Polynomials.lean) provides the output bound for translates. Taking no constraints and zero translation gives Theorem A.

## Scope, evidence and credit

The formalization excludes arbitrary polynomial images on the whole field, the paper's counterexample, extremality for arbitrary polynomials on the valuation ring and its classification, and first-order decidability of $\mathbb F_p((t))$. Realization gives no general assertion about infinite tuples, unbounded heights, disequalities or products of unknowns. The alternative Hensel lift and finite Python checks are outside the proofs.

The project pins [Lean 4.35.0](lean-toolchain) and a [Mathlib revision](lakefile.toml). The [configuration](comparator.json) selects 20 theorems and no separate definitions. The Challenge imports only Mathlib. The [Solution](ValuedImagesSolution.lean) re-exports the companion proofs, with the support bound in `Example.lean` extracted into its own theorem. The separate surjectivity lemmas and the maximality bridge are library results outside the selection.

On 2026-12-28 the project reported that the default build with warnings treated as errors, the separate Challenge build and the six-kernel Comparator run on Colab High-RAM Linux passed. Comparator exited with code 0. The Solution had zero `sorry` placeholders and the only permitted axioms were `propext`, `Quot.sound` and `Classical.choice`. [Review notes and provenance](formalization.yaml) record the commands and the source comparison. This project check makes no claim of Palomar submission, approval or registration.

Peiwei Wu and Qian Peng developed the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the paper. They credit Antigravity and Codex with assistance in proof exploration, Lean formalization, verification scripts and drafting. Codex also prepared the comparison files and reviewed statement alignment. No independent human review of the Lean proofs is claimed.

[MIT License](LICENSE) · Copyright (c) 2026 Peiwei Wu and Qian Peng
