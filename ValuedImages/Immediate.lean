module

public import ValuedImages.Images
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
namespace ValuedImages
open Polynomial Filter IntermediateField
universe u

variable {K : Type u} {G L H : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero G]
  [LinearOrderedCommGroupWithZero H] {v : Valuation K G} {w : Valuation L H}

/-- Surjectivity on values and on residue classes of integral elements. -/
def Immediate (ι : K →+* L) (w : Valuation L H) : Prop :=
  (∀ x, ∃ a, w (ι a) = w x) ∧
  (∀ x, w x ≤ 1 → ∃ a, w (ι a) ≤ 1 ∧ w (x - ι a) < 1)

/-- No proper immediate valued field extension. -/
def MaximalField (v : Valuation K G) : Prop :=
  ∀ (E Δ : Type u) [Field E] [LinearOrderedCommGroupWithZero Δ]
    (ι : K →+* E) (t : Valuation E Δ), v.IsEquiv (t.comap ι) →
    Immediate ι t → Function.Surjective ι

theorem immediate_iff (ι : K →+* L) :
    Immediate ι w ↔ ∀ x : L, x ≠ 0 → ∃ a, w (x - ι a) < w x := by
  constructor
  · rintro ⟨hv,hr⟩ x hx
    obtain ⟨a,ha⟩ := hv x
    have nz := w.ne_zero_iff.mpr hx
    obtain ⟨b,_,hb⟩ := hr (x / ι a) (by rw [w.map_div,ha,div_self nz])
    have e := mul_lt_mul_of_pos_left hb (w.pos_iff.mpr (show ι a ≠ 0 from
      w.ne_zero_iff.mp (ha ▸ nz)))
    rw [←w.map_mul,mul_sub,mul_div_cancel₀ _ (w.ne_zero_iff.mp (ha ▸ nz)),mul_one,ha] at e
    exact ⟨a*b,by rwa [map_mul]⟩
  · intro h
    constructor
    · intro x
      by_cases e : x = 0
      · exact ⟨0,by simp [e]⟩
      obtain ⟨a,ha⟩ := h x e
      rw [w.map_sub_swap] at ha
      exact ⟨a,w.map_eq_of_sub_lt ha⟩
    · intro x hx
      by_cases e : x = 0
      · exact ⟨0,by simp,by simp [e]⟩
      obtain ⟨a,ha⟩ := h x e
      refine ⟨a,?_,ha.trans_le hx⟩
      rw [w.map_sub_swap] at ha
      exact (w.map_eq_of_sub_lt ha).le.trans hx

theorem extend_valuation (v : Valuation K G) (ι : K →+* L) :
    ∃ A : ValuationSubring L, v.IsEquiv (A.valuation.comap ι) := by
  let f : v.valuationSubring →+* L := ι.comp v.valuationSubring.toSubring.subtype
  obtain ⟨A,ha,h⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : v.valuationSubring →+* A := f.codRestrict A.toSubring ha
  refine ⟨A,Valuation.isEquiv_iff_val_le_one.mpr ?_⟩
  intro x
  constructor
  · intro hx
    exact A.valuation_le_one (g ⟨x,hx⟩)
  · intro hx
    by_contra he
    have nx : x ≠ 0 := by intro e; simp [e] at he
    have hi := (v.one_lt_val_iff nx).mp (lt_of_not_ge he)
    let y : v.valuationSubring := ⟨x⁻¹,hi.le⟩
    have hy : g y ∈ IsLocalRing.maximalIdeal A := by
      change y ∈ Ideal.comap g (IsLocalRing.maximalIdeal A)
      rw [IsLocalRing.maximalIdeal_comap]
      exact (Valuation.mem_maximalIdeal_iff K v).mpr hi
    have hz : A.valuation (ι (x⁻¹)) < 1 := (A.valuation_lt_one_iff _).mp hy
    rw [map_inv₀,←A.valuation.one_lt_val_iff ((_root_.map_ne_zero ι).mpr nx)] at hz
    exact hz.not_ge hx

def Near (w : Valuation L H) (x y : L) := w (x-y) < w x

theorem Near.eq {x y : L} (h : Near w x y) : w y = w x := by
  apply w.map_eq_of_sub_lt
  rw [w.map_sub_swap]; exact h

theorem Near.pos {x y : L} (h : Near w x y) : 0 < w x := zero_le.trans_lt h

theorem Near.mul {x y a b : L} (h : Near w x a) (k : Near w y b) : Near w (x*y) (a*b) := by
  unfold Near
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by rw [sub_mul,mul_sub]; abel,map_mul]
  apply w.map_add_lt
  · rw [map_mul]; exact mul_lt_mul_of_pos_right h k.pos
  · rw [map_mul,h.eq]; exact mul_lt_mul_of_pos_left k h.pos

theorem Near.inv {x a : L} (h : Near w x a) : Near w x⁻¹ a⁻¹ := by
  have hx := w.pos_iff.mp h.pos
  have ha := w.pos_iff.mp (h.eq.symm ▸ h.pos : 0 < w a)
  unfold Near
  rw [inv_sub_inv hx ha,w.map_div,w.map_sub_swap,w.map_mul,w.map_inv,
    div_lt_iff₀ (mul_pos h.pos (w.pos_iff.mpr ha)),inv_mul_cancel_left₀ h.pos.ne',h.eq]
  exact h

theorem Near.div {x y a b : L} (h : Near w x a) (k : Near w y b) : Near w (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul k.inv

theorem near_roots (w : Valuation L H) (x y : L) (t : Multiset L)
    (h : ∀ z ∈ t, w (x-y) < w (x-z)) :
    Near w (t.map (fun z => x-z)).prod (t.map (fun z => y-z)).prod := by
  induction t using Multiset.induction_on with
  | empty => simp [Near]
  | @cons a t ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    apply Near.mul _ (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))
    unfold Near
    rw [sub_sub_sub_cancel_right]
    exact h _ (Multiset.mem_cons_self ..)

end ValuedImages
