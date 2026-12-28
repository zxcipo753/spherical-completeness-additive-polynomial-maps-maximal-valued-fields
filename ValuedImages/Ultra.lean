module

public import ValuedImages.Retraction
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section
noncomputable section
namespace ValuedImages
open Filter
variable {K G α : Type*} [Field K] [LinearOrderedCommGroupWithZero G] (U : Ultrafilter α)

abbrev Ultra (U : Ultrafilter α) (X : Type*) := Germ (U : Filter α) X

instance ultraValues : LinearOrderedCommGroupWithZero (Ultra U G) where
  __ := Germ.instGroupWithZero
  __ := Germ.instLinearOrder
  __ := Germ.instOrderBot
  mul_comm := mul_comm
  isBot_zero := fun x => Germ.inductionOn x fun _ => Germ.coe_le.mpr
    (Eventually.of_forall fun _ => zero_le)
  mul_lt_mul_of_pos_left x := Germ.inductionOn x fun _ hx y z =>
    Germ.inductionOn₂ y z fun _ _ h => Germ.coe_lt.mpr <|
      (Germ.coe_lt.mp hx).mp <| (Germ.coe_lt.mp h).mono fun _ => mul_lt_mul_of_pos_left

instance ultraAlgebra : Algebra K (Ultra U K) :=
  Algebra.ofModule
    (fun a x y => Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <|
      Eventually.of_forall fun t => mul_assoc a (f t) (g t))
    (fun a x y => Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <|
      Eventually.of_forall fun t => mul_left_comm (f t) a (g t))

theorem diag (a : K) : algebraMap K (Ultra U K) a = Germ.const a := by
  change (a • (1 : Ultra U K)) = _
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => mul_one a)

def ultraVal (v : Valuation K G) : Valuation (Ultra U K) (Ultra U G) where
  toFun := Germ.map v
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_zero v)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_one v)
  map_mul' x y := Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <|
    Eventually.of_forall fun t => v.map_mul (f t) (g t)
  map_add_le_max' x y := Germ.inductionOn₂ x y fun f g => by
    change Germ.map v _ ≤ max (Germ.map v _) (Germ.map v _)
    rw [Germ.max_def]
    exact Germ.coe_le.mpr (Eventually.of_forall fun t => v.map_add (f t) (g t))

def diagonalVal (v : Valuation K G) : Valuation K (Ultra U G) :=
  (ultraVal U v).comap (algebraMap K (Ultra U K))

theorem diagVal (v : Valuation K G) (a : K) : diagonalVal U v a = Germ.const (v a) := by
  rw [diagonalVal,Valuation.comap_apply,diag]
  rfl

theorem diag_le (v : Valuation K G) (a b : K) :
    diagonalVal U v a ≤ diagonalVal U v b ↔ v a ≤ v b := by
  rw [diagVal,diagVal,Germ.const_le_iff]

theorem diag_sc {v : Valuation K G} (sc : Spherical v) :
    CompleteCuts (diagonalVal U v) := by
  intro C hn hr
  refine sc.cuts C hn fun B hB => ⟨(hr _ hB).1,?_⟩
  exact fun a ha b hb x hx => (hr _ hB).2 a ha b hb x ((diag_le _ _ _ _).mpr hx)

theorem ultraSamples (v : Valuation K G) :
    ∃ σ : α → Ultra U K → K, Samples (diagonalVal U v) (ultraVal U v) (U : Filter α) σ := by
  have rep (x : Ultra U K) : ∃ f : α → K, (f : Ultra U K) = x :=
    Germ.inductionOn x fun f => ⟨f,rfl⟩
  choose f hf using rep
  refine ⟨fun t x => f x t,fun _ => rfl,?_,?_,?_,?_,?_⟩
  · intro a
    exact Germ.coe_eq.mp ((hf _).trans (diag U a))
  · intro x y
    exact Germ.coe_eq.mp (show (f (x+y) : Ultra U K) = (f x : Ultra U K) + (f y : Ultra U K)
      by rw [hf,hf,hf])
  · intro x y
    exact Germ.coe_eq.mp (show (f (x*y) : Ultra U K) = (f x : Ultra U K) * (f y : Ultra U K)
      by rw [hf,hf,hf])
  · intro x y
    have e : ultraVal U v x ≤ ultraVal U v y ↔
        ∀ᶠ t in (U : Filter α), v (f x t) ≤ v (f y t) := by
      conv => lhs; rw [←hf x,←hf y]
      exact Germ.coe_le
    simp only [diag_le,e]
  · intro x y h
    rw [←hf x,←hf y] at h
    have he : ∀ᶠ t in (U : Filter α), v (f x t) < v (f y t) := Germ.coe_lt.mp h
    filter_upwards [he] with t ht
    rw [diagVal,diagVal,Germ.const_lt_iff]
    exact ht

end ValuedImages
