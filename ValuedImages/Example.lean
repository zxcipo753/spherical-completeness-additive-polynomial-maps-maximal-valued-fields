module

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace ValuedImages.Binary
open HahnSeries

/-- Formal Laurent series over the two-element field. -/
abbrev Series := HahnSeries ℤ (ZMod 2)

local instance : CharP Series 2 := charP_of_injective_ringHom
  (HahnSeries.C_injective (Γ := ℤ) (R := ZMod 2)) 2

def t : Series := single 1 1

theorem square_coeff (x : Series) (n : ℤ) :
    (x^2).coeff n = if n % 2 = 0 then x.coeff (n/2) else 0 := by
  classical
  rw [sq,coeff_mul]
  let s := Finset.antidiagonal x.isPWO_support x.isPWO_support n
  let f (a : ℤ × ℤ) := x.coeff a.1 * x.coeff a.2
  let d (a : ℤ × ℤ) := a.1 = a.2
  have off : ∑ a ∈ s with ¬d a, f a = 0 := by
    refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
    · intro a _
      exact CharTwo.add_eq_zero.mpr (mul_comm _ _)
    · intro a h _
      exact fun e => (Finset.mem_filter.mp h).2 (congrArg Prod.snd e)
    · intro a h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
      obtain ⟨h3,h4,h5⟩ := Finset.mem_antidiagonal.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr
        ⟨h4,h3,(add_comm _ _).trans h5⟩,fun e => h2 e.symm⟩
    · intro a _; rfl
  rw [←Finset.sum_filter_add_sum_filter_not s d f,off,add_zero]
  split
  next h =>
    rw [Finset.sum_eq_single (n/2,n/2)]
    · exact (show ∀ a : ZMod 2, a*a = a by decide) _
    · rintro ⟨i,j⟩ h' ne
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h'
      have eq : i+j=n := (Finset.mem_antidiagonal.mp h1).2.2
      change i = j at h2
      exact (ne (Prod.ext (show i = n/2 by omega) (show j = n/2 by omega))).elim
    · intro hn
      by_cases e : x.coeff (n/2) = 0
      · simp [f,e]
      · have he := (x.mem_support _).mpr e
        exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr
          ⟨he,he,show n/2+n/2=n by omega⟩,rfl⟩)).elim
  next h =>
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    have eq : i+j=n := (Finset.mem_antidiagonal.mp h1).2.2
    change i = j at h2
    omega

theorem sectionSeries_bdd (a : Series) (r : ℤ) :
    BddBelow (Function.support fun n => a.coeff (2*n+r)) := by
  refine ⟨(a.order-r)/2, fun n hn => ?_⟩
  have e : a.order ≤ 2*n+r := order_le_of_coeff_ne_zero hn
  omega

def sectionSeries (a : Series) (r : ℤ) : Series :=
  ofSuppBddBelow (fun n => a.coeff (2*n+r)) (sectionSeries_bdd a r)

def left (x y : Series) := x^2 + t*y^2
def right (y z : Series) := z^2 + (t+t^2)*y^2

theorem left_onto (a : Series) : ∃ x y, left x y = a := by
  refine ⟨sectionSeries a 0,sectionSeries a 1,HahnSeries.ext ?_⟩
  funext n
  rw [left,t,coeff_add,coeff_single_mul,one_mul,square_coeff,square_coeff]
  by_cases h : n % 2 = 0
  · simp only [h,ite_true,show (n-1)%2 ≠ 0 by omega,ite_false,add_zero]
    change a.coeff (2*(n/2)+0) = _
    rw [show 2*(n/2)+0=n by omega]
  · rw [ite_eq_right h,ite_eq_left (show (n-1)%2 = 0 by omega),zero_add]
    change a.coeff (2*((n-1)/2)+1) = _
    rw [show 2*((n-1)/2)+1=n by omega]

theorem right_eq (y z : Series) : right y z = left (z+t*y) y := by
  rw [right,left,add_pow_char,mul_pow,add_mul]
  abel

theorem right_onto (a : Series) : ∃ y z, right y z = a := by
  obtain ⟨x,y,h⟩ := left_onto a
  exact ⟨y,x-t*y,by rw [right_eq,sub_add_cancel,h]⟩

theorem joint_sum (x y z : Series) : left x y + right y z = (x+(z+t*y))^2 := by
  rw [right_eq,left,left,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,add_pow_char x (z+t*y)]

theorem joint_iff (a d : Series) :
    (∃ x y z, left x y = a ∧ right y z = d) ↔ ∃ s, a+d=s^2 := by
  constructor
  · rintro ⟨x,y,z,rfl,rfl⟩; exact ⟨_,joint_sum x y z⟩
  · rintro ⟨s,h⟩
    obtain ⟨x,y,hx⟩ := left_onto a
    refine ⟨x,y,s-x-t*y,hx,?_⟩
    apply add_left_cancel (a := a)
    rw [←hx,joint_sum,sub_add_cancel,add_sub_cancel, hx,h]

def precision (x y z : Series) :=
  min (0-left x y).orderTop (t-right y z).orderTop

theorem origin_best : precision 0 0 0 = 1 ∧ ∀ x y z, precision x y z ≤ 1 := by
  constructor
  · simp [precision,left,right,t,orderTop_single]
  intro x y z
  by_contra! h
  have e : (1 : WithTop ℤ) < (0-left x y).orderTop ∧ 1 < (t-right y z).orderTop :=
    lt_min_iff.mp h
  have hl := coeff_eq_zero_of_lt_orderTop (i := (1 : ℤ)) e.1
  have hr := coeff_eq_zero_of_lt_orderTop (i := (1 : ℤ)) e.2
  rw [coeff_sub,coeff_zero,zero_sub,neg_eq_zero] at hl
  rw [t,coeff_sub,coeff_single_same,sub_eq_zero] at hr
  have eq := congrArg (fun u : Series => u.coeff 1) (joint_sum x y z)
  simp [square_coeff,hl,←hr] at eq

def evenPart (u : Series) := (sectionSeries u 0)^2

theorem even_coeff (u : Series) (n : ℤ) :
    (evenPart u).coeff n = if n % 2 = 0 then u.coeff n else 0 := by
  rw [evenPart,square_coeff]
  split
  next h =>
    change u.coeff (2*(n/2)+0) = u.coeff n
    rw [show 2*(n/2)+0=n by omega]
  next => rfl

/-- All targets whose sum has a first nonzero odd coefficient. -/
theorem odd_precision (a d : Series) (r : ℤ) (odd : r % 2 ≠ 0)
    (at_r : (a+d).coeff r ≠ 0) (first : ∀ n < r, n % 2 ≠ 0 → (a+d).coeff n = 0) :
    (∃ x y z, left x y = a ∧ right y z = a + evenPart (a+d) ∧
      min (a-left x y).orderTop (d-right y z).orderTop = (r : WithTop ℤ)) ∧
    ∀ x y z, min (a-left x y).orderTop (d-right y z).orderTop ≤ (r : WithTop ℤ) := by
  constructor
  · obtain ⟨x,y,z,hx,hz⟩ := (joint_iff a (a+evenPart (a+d))).mpr
      ⟨sectionSeries (a+d) 0,by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]; rfl⟩
    refine ⟨x,y,z,hx,hz,?_⟩
    rw [hx,hz,sub_self,orderTop_zero,min_eq_right le_top,CharTwo.sub_eq_add,←add_assoc,add_comm d a]
    apply orderTop_eq_of_le
    · rw [mem_support,coeff_add,even_coeff,ite_eq_right odd,add_zero]
      exact at_r
    · intro n hn
      apply le_of_not_gt
      intro lt
      rw [mem_support,coeff_add,even_coeff] at hn
      split at hn
      · exact hn (CharTwo.add_self_eq_zero _)
      next h => exact hn (by rw [first n lt h,zero_add])
  · intro x y z
    apply le_trans min_orderTop_le_orderTop_add
    rw [sub_add_sub_comm,joint_sum]
    apply orderTop_le_of_coeff_ne_zero
    rw [coeff_sub,square_coeff,ite_eq_right odd,sub_zero]
    exact at_r

theorem first_odd (u : Series) (h : ¬ ∃ s : Series, u = s^2) :
    ∃ r : ℤ, r % 2 ≠ 0 ∧ u.coeff r ≠ 0 ∧ ∀ n < r, n % 2 ≠ 0 → u.coeff n = 0 := by
  let y := u - evenPart u
  have hy : y ≠ 0 := fun e => h ⟨sectionSeries u 0,sub_eq_zero.mp e⟩
  have hn := (coeff_order_eq_zero (x := y)).not.mpr hy
  have k : y.order % 2 ≠ 0 := by
    intro e
    exact hn (by rw [show y = u-evenPart u from rfl,coeff_sub,even_coeff,ite_eq_left e,sub_self])
  have eq (i : ℤ) (hi : i % 2 ≠ 0) : y.coeff i = u.coeff i := by
    rw [show y = u-evenPart u from rfl,coeff_sub,even_coeff,ite_eq_right hi,sub_zero]
  refine ⟨y.order,k,by rwa [←eq _ k],fun n hlt ho => ?_⟩
  rw [←eq n ho]
  exact coeff_eq_zero_of_lt_order hlt

end ValuedImages.Binary
