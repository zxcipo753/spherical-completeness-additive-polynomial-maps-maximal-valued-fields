module
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Finite
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
/-!
# Additive polynomial images over maximal valued fields
Mathlib valuations are multiplicative. Smaller values mean better precision and zero
means exact equality. The least additive order across coordinates becomes a supremum
of multiplicative values. Example 1.1 uses additive Laurent series orders directly.
-/
@[expose] public section
noncomputable section
namespace ValuedImages
section
variable {K G M I : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  [AddCommGroup M]
/-- A nonempty set containing each closed ball centered at a member with radius
given by the distance to another member. -/
def Round (w : M → G) (B : Set M) : Prop :=
  B.Nonempty ∧ ∀ a ∈ B, ∀ b ∈ B, ∀ x, w (x - a) ≤ w (b - a) → x ∈ B
/-- A family totally ordered by inclusion. The empty family is allowed. -/
def Nest (C : Set (Set M)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A
/-- Every nest of closed balls with radii represented in the field has a common point. -/
def Spherical (v : Valuation K G) : Prop :=
  ∀ C : Set (Set K), Nest C →
  (∀ B ∈ C, ∃ a r : K, B = {x | v (x - a) ≤ v r}) → ∃ x, ∀ B ∈ C, x ∈ B
/-- Intersection for nests of round sets, allowing cuts without an endpoint. -/
def CompleteCuts (w : M → G) : Prop :=
  ∀ C : Set (Set M), Nest C → (∀ B ∈ C, Round w B) → ∃ x, ∀ B ∈ C, x ∈ B
variable [Fintype I]
/-- The largest weighted coordinate value, or zero for an empty product. -/
def weight (v : Valuation K G) (g : I → G) (x : I → K) : G :=
  Finset.univ.sup fun i => v (x i) * g i
end
section
open Polynomial Filter IntermediateField
universe u
variable {K : Type u} {G L H : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero G]
  [LinearOrderedCommGroupWithZero H] {v : Valuation K G} {w : Valuation L H}
/-- The base represents every value and every residue class of integral elements. -/
def Immediate (ι : K →+* L) (w : Valuation L H) : Prop :=
  (∀ x, ∃ a, w (ι a) = w x) ∧
  (∀ x, w x ≤ 1 → ∃ a, w (ι a) ≤ 1 ∧ w (x - ι a) < 1)
/-- No proper immediate extension with field and value type in the universe of K.
This is proved equivalent to spherical completeness, which rules out proper immediate
extensions in every universe. -/
def MaximalField (v : Valuation K G) : Prop :=
  ∀ (E Δ : Type u) [Field E] [LinearOrderedCommGroupWithZero Δ]
    (ι : K →+* E) (t : Valuation E Δ), v.IsEquiv (t.comap ι) →
    Immediate ι t → Function.Surjective ι
end
section
open Polynomial
universe u
variable {K : Type u} {I J G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
/-- The identity P(X + Y) = P(X) + P(Y) in two disjoint blocks of indeterminates. -/
def AdditivePoly (P : MvPolynomial I K) : Prop :=
  let x : I → MvPolynomial (I ⊕ I) K := fun i : I => MvPolynomial.X (Sum.inl i)
  let y : I → MvPolynomial (I ⊕ I) K := fun i : I => MvPolynomial.X (Sum.inr i)
  MvPolynomial.aeval (x+y) P = MvPolynomial.aeval x P + MvPolynomial.aeval y P
end
section
open Submodule Filter
variable {K L G I α : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero G] {v : Valuation K G} {w : Valuation L G}
  {l : Filter α} {σ : α → L → K}
/-- The span of 1 and the powers of the entries with exponents p^j for 0 ≤ j ≤ h. -/
def towerSpace (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (p h : ℕ) (x : I → A) : Submodule K A :=
  span K (insert 1 (Set.range fun t : I × Fin (h+1) => x t.1 ^ (p ^ t.2.val)))
/-- The span of 1 and coordinate powers of exponent p^j with j ≤ h. In characteristic
zero the exponential characteristic p is 1, giving the affine linear functions. -/
def Affine (K : Type*) [Field K] (I : Type*) (p h : ℕ) : Submodule K ((I → K) → K) :=
  towerSpace K p h (fun i (x : I → K) => x i)
/-- Descent for Theorem 2.2. One tuple matches or improves the precision
eventually along the ultrafilter for each test separately. -/
theorem descend [Finite I] (s : Spherical v) (p h : ℕ) [ExpChar K p] (U : Ultrafilter α)
    (u : α → I → K) :
    ∃ x : I → K, ∀ g ∈ Affine K I p h, ∀ᶠ t in (U : Filter α), v (g x) ≤ v (g (u t)) := by sorry
end
section
open Filter
variable {K G I J T : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G} {p h : ℕ}
/-- One weak or strict bound on an affine additive function. A zero representative
gives an equation in the weak case and the empty set in the strict case. -/
def Condition (v : Valuation K G) (p h : ℕ) (B : Set (I → K)) : Prop :=
  ∃ g ∈ Affine K I p h, ∃ r : K, B = {x | v (g x) ≤ v r} ∨ B = {x | v (g x) < v r}
/-- For each fixed positive tuple length and height bound, every finitely satisfiable
set of conditions has a common solution. -/
def Realization (v : Valuation K G) (p : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ h : ℕ, ∀ C : Set (Set (Fin n → K)), (∀ B ∈ C, Condition v p h B) → (∀ t : Finset C, ∃ x, ∀ i ∈ t, x ∈ i.val) → ∃ x, ∀ B ∈ C, x ∈ B
/-- Theorem 2.2 with spherical completeness in place of maximality. -/
theorem realization_iff (v : Valuation K G) (p : ℕ) [ExpChar K p] :
    Spherical v ↔ Realization v p := by sorry
variable [Fintype J]
/-- The largest coordinate value, with the empty supremum equal to zero. -/
def size (v : Valuation K G) (y : J → K) : G := Finset.univ.sup fun j => v (y j)
/-- Every nest of closed balls relative to Y with centers in Y meets in Y. -/
def ImageSpherical (v : Valuation K G) (Y : Set (J → K)) : Prop :=
  ∀ C : Set (Set (J → K)), Nest C →
    (∀ B ∈ C, ∃ a ∈ Y, ∃ r : K, B = {y ∈ Y | size v (y-a) ≤ v r}) →
    ∃ y ∈ Y, ∀ B ∈ C, y ∈ B
/-- The common solutions to all conditions in C. -/
def Solutions (C : Set (Set (I → K))) : Set (I → K) := {x | ∀ B ∈ C, x ∈ B}

/-- Corollary 2.3 for affine functions with a separate bound on output heights. -/
theorem constrained [Finite I] (sc : Spherical v) (p : ℕ) [ExpChar K p] (h k : ℕ)
    (C : Set (Set (I → K))) (hc : ∀ B ∈ C, Condition v p h B) (hx : (Solutions C).Nonempty)
    (P : (I → K) → J → K) (hp : ∀ j, (fun x => P x j) ∈ Affine K I p k) :
    ImageSpherical v (P '' Solutions C) ∧
      ∀ b : J → K, ∃ x ∈ Solutions C, ∀ y ∈ Solutions C,
        size v (b - P x) ≤ size v (b - P y) := by sorry
end
section
variable {K G I J : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G}
/-- Theorem 2.2. Simultaneous realization characterizes maximality. -/
theorem simultaneous_realization (v : Valuation K G) (p : ℕ) [ExpChar K p] :
    MaximalField v ↔ Realization v p := by sorry
/-- Lemma 3.1. Nested balls specified by lower sets of values containing zero intersect. -/
theorem cut_nests (hm : MaximalField v) {T : Type*} (a : T → K) (S : T → Set G)
    (hs : ∀ i, IsLowerSet (S i)) (hz : ∀ i, 0 ∈ S i)
    (hn : Nest (Set.range fun i => {x | v (x-a i) ∈ S i})) :
    ∃ x, ∀ i, v (x-a i) ∈ S i := by sorry
/-- Lemma 3.1 for weighted finite products, even with weights outside the value image. -/
theorem weighted_cut_nests [Fintype I] (hm : MaximalField v) (g : I → G)
    {T : Type*} (a : T → I → K) (S : T → Set G) (hs : ∀ i, IsLowerSet (S i))
    (hz : ∀ i, 0 ∈ S i) (hn : Nest (Set.range fun i => {x | weight v g (x-a i) ∈ S i})) :
    ∃ x, ∀ i, weight v g (x-a i) ∈ S i := by sorry
variable [Fintype I] [Fintype J]
/-- Evaluate every coordinate polynomial on the same input tuple. -/
def polynomialMap (P : J → MvPolynomial I K) (x : I → K) (j : J) : K :=
  MvPolynomial.eval x (P j)
/-- Theorem A. The image is spherically complete and each target has a best approximation. -/
theorem theoremA (hm : MaximalField v) (P : J → MvPolynomial I K) (hp : ∀ j, AdditivePoly (P j)) :
    ImageSpherical v (Set.range (polynomialMap P)) ∧
      ∀ b : J → K, ∃ x : I → K, ∀ y : I → K,
        size v (b - polynomialMap P x) ≤ size v (b - polynomialMap P y) := by sorry
/-- Scalar case. A translate of an additive polynomial attains minimum multiplicative value. -/
theorem translated_scalar (hm : MaximalField v) (P : MvPolynomial I K) (hp : AdditivePoly P)
    (c : K) : ∃ x : I → K, ∀ y : I → K,
      v (MvPolynomial.eval x P + c) ≤ v (MvPolynomial.eval y P + c) := by sorry
/-- Corollary 2.3. Both conclusions persist for translates on nonempty solution sets. -/
theorem constrained_images (hm : MaximalField v) (p : ℕ) [ExpChar K p] (h : ℕ)
    (C : Set (Set (I → K))) (hc : ∀ B ∈ C, Condition v p h B)
    (hx : (Solutions C).Nonempty) (P : J → MvPolynomial I K) (hp : ∀ j, AdditivePoly (P j))
    (c : J → K) :
    ImageSpherical v ((fun x => c + polynomialMap P x) '' Solutions C) ∧
    ∀ b : J → K, ∃ x ∈ Solutions C, ∀ y ∈ Solutions C,
      size v (b - (c + polynomialMap P x)) ≤ size v (b - (c + polynomialMap P y)) := by sorry
end
section
open Submodule
variable {K G M : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  [AddCommGroup M] [Module K M] {v : Valuation K G} {w : M → G}
  {I : Type} [Fintype I] {b : I → M}
/-- A definite ultrametric value on a vector space, homogeneous for the base valuation. -/
structure Space (v : Valuation K G) (w : M → G) : Prop where
  zero : ∀ x, w x = 0 ↔ x = 0
  sub : ∀ x y, w (x-y) ≤ max (w x) (w y)
  scale : ∀ (a : K) x, w (a • x) = v a * w x
/-- A separated family consists of nonzero vectors with no cancellation of the largest
term value. The reverse bound follows from the valued vector space laws. -/
def Sep (v : Valuation K G) (w : M → G) (b : I → M) : Prop :=
  (∀ i, b i ≠ 0) ∧ ∀ (a : I → K) i, v (a i) * w (b i) ≤ w (∑ j, a j • b j)
/-- Lemma 3.2. Extend a separated family inside V to a separated spanning family. -/
theorem Sep.extend (sb : Sep v w b) (s : Space v w) (hc : CompleteCuts v)
    (V : Submodule K M) [Module.Finite K V] (hb : ∀ i, b i ∈ V) :
    ∃ (J : Type) (_ : Fintype J) (d : J → M), Sep v w d ∧
      Set.range b ⊆ Set.range d ∧ span K (Set.range d) = V := by sorry
/-- Separated families are linearly independent, so the extension is a basis. -/
theorem Sep.independent (sb : Sep v w b) (s : Space v w) : LinearIndependent K b := by sorry
variable {J : Type} [Fintype J] {g : J → G}
/-- Lemma 3.3. A weighted isometry on row combinations gives a bounded right inverse. -/
theorem weighted_inverse [DecidableEq I] (hc : CompleteCuts v)
    (A : Matrix I J K) (β : I → G) (hp : ∀ i, 0 < β i) (hg : ∀ j, 0 < g j)
    (h : ∀ u : I → K, weight v g (∑ i, u i • A i) = weight v β u) :
    ∃ B : Matrix J I K, A * B = 1 ∧ ∀ j i, v (B j i) * β i ≤ g j := by sorry
end
section
open Filter Submodule
variable {K L G α : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G} {w : Valuation L G} {I : Type} [Fintype I]
/-- Lemma 3.4 uses a decomposition without cancellation for p-th power coefficients. -/
theorem power_basis (hc : CompleteCuts v) (p : ℕ) [Fact p.Prime] [CharP K p] (c : I → K) :
    ∃ (J : Type) (_ : Fintype J) (d : J → K) (a : I → J → K),
      (∀ i, ∑ j, a i j ^ p * d j = c i) ∧
      ∀ (u : J → K) j, v (u j ^ p * d j) ≤ v (∑ k, u k ^ p * d k) := by sorry
end
section
open FirstOrder FirstOrder.Language Filter
/-- The single binary relation symbol for comparing values. -/
inductive Comparison : ℕ → Type
  | le : Comparison 2
/-- The first-order language of rings with valuation comparison. -/
def valuedLanguage : Language where
  Functions := ringFunc
  Relations := Comparison
variable {K L G A : Type*} [Field K] [Field L] [Algebra K L] [Field A]
  [LinearOrderedCommGroupWithZero G] {v : Valuation K G} {w : Valuation L G}
/-- Interpret the ring symbols in the field and the binary relation by value comparison. -/
@[instance_reducible]
def structureOf (v : Valuation K G) : valuedLanguage.Structure K where
  funMap := fun {n} f => match n, f with
    | _, .add => fun x => x 0 + x 1
    | _, .mul => fun x => x 0 * x 1
    | _, .neg => fun x => -x 0
    | _, .zero => fun _ => 0
    | _, .one => fun _ => 1
  RelMap := fun {n} f => match n, f with
    | _, .le => fun x => v (x 0) ≤ v (x 1)
/-- The algebra map preserves and reflects every first-order formula in this language.
Agreement of the valuations on the base in a common ordered group is a separate hypothesis. -/
def Elementary (v : Valuation K G) (w : Valuation L G) : Prop :=
  let _ := structureOf v
  let _ := structureOf w
  ∃ e : K ↪ₑ[valuedLanguage] L, ⇑e = algebraMap K L
/-- Theorem 2.1. The linear functional fixes 1, is bounded on V and commutes with
Frobenius on D. Restricting it to V gives the stated local retraction. -/
theorem local_retraction (hm : MaximalField v) (el : Elementary v w)
    (ev : ∀ a, w (algebraMap K L a) = v a) (p : ℕ) [Fact p.Prime] [CharP K p]
    (D V : Submodule K L) [Module.Finite K D] [Module.Finite K V]
    (h1 : (1 : L) ∈ D) (hd : D ≤ V) (hf : ∀ z ∈ D, z ^ p ∈ V) :
    ∃ f : L →ₗ[K] K, f 1 = 1 ∧ (∀ z ∈ V, v (f z) ≤ w z) ∧
      ∀ z ∈ D, f (z ^ p) = (f z)^p := by sorry
/-- Lemma 3.4. In an elementary extension, p-th powers preserve separation over the base. -/
theorem frobenius_separation (hm : MaximalField v) (el : Elementary v w)
    (ev : ∀ a, w (algebraMap K L a) = v a) (p : ℕ) [Fact p.Prime] [CharP K p]
    {I : Type} [Fintype I] {b : I → L} (hb : Sep v (⇑w) b) :
    Sep v (⇑w) (fun i => b i ^ p) := by sorry
end

end ValuedImages

namespace ValuedImages.Binary
open HahnSeries
/-- Binary Laurent series as Hahn series with integer exponents over the two-element field. -/
abbrev Series := HahnSeries ℤ (ZMod 2)
/-- The coefficient embedding gives characteristic two. -/
local instance : CharP Series 2 := charP_of_injective_ringHom
  (HahnSeries.C_injective (Γ := ℤ) (R := ZMod 2)) 2
/-- The uniformizer of additive order one. -/
def t : Series := single 1 1
/-- Bounding proof for `sectionSeries` support. -/
theorem sectionSeries_bdd (a : Series) (r : ℤ) :
    BddBelow (Function.support fun n => a.coeff (2*n+r)) := by sorry
/-- Take coefficients at exponents of the form 2n + r and reindex by n. -/
def sectionSeries (a : Series) (r : ℤ) : Series :=
  ofSuppBddBelow (fun n => a.coeff (2*n+r)) (sectionSeries_bdd a r)
/-- First output of the map in Example 1.1. -/
def left (x y : Series) := x^2 + t*y^2
/-- Second output, sharing the variable y with the first. -/
def right (y z : Series) := z^2 + (t+t^2)*y^2
/-- The smaller error order at (0, t). The zero series has order ∞. -/
def precision (x y z : Series) :=
  min (0-left x y).orderTop (t-right y z).orderTop
/-- The part supported on even exponents, written as a square. -/
def evenPart (u : Series) := (sectionSeries u 0)^2
/-- Example 1.1. A pair occurs exactly when its sum is a square. -/
theorem joint_iff (a d : Series) :
    (∃ x y z, left x y = a ∧ right y z = d) ↔ ∃ s, a+d=s^2 := by sorry
/-- At (0, t) the zero input attains the best precision, one. -/
theorem origin_best : precision 0 0 0 = 1 ∧ ∀ x y z, precision x y z ≤ 1 := by sorry
/-- A nonsquare has a least odd exponent with nonzero coefficient. -/
theorem first_odd (u : Series) (h : ¬ ∃ s : Series, u = s^2) :
    ∃ r : ℤ, r % 2 ≠ 0 ∧ u.coeff r ≠ 0 ∧ ∀ n < r, n % 2 ≠ 0 → u.coeff n = 0 := by sorry
/-- The least odd exponent with nonzero coefficient in the sum gives the optimal precision.
Keep the first target coordinate and replace the sum by its even part. -/
theorem odd_precision (a d : Series) (r : ℤ) (odd : r % 2 ≠ 0)
    (at_r : (a+d).coeff r ≠ 0) (first : ∀ n < r, n % 2 ≠ 0 → (a+d).coeff n = 0) :
    (∃ x y z, left x y = a ∧ right y z = a + evenPart (a+d) ∧
      min (a-left x y).orderTop (d-right y z).orderTop = (r : WithTop ℤ)) ∧
    ∀ x y z, min (a-left x y).orderTop (d-right y z).orderTop ≤ (r : WithTop ℤ) := by sorry
end ValuedImages.Binary
