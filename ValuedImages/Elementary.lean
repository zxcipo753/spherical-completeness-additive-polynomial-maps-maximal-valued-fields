module

public import ValuedImages.Maximal
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Algebra.Ring.Basic

@[expose] public section
noncomputable section
namespace ValuedImages
open FirstOrder FirstOrder.Language Filter

inductive Comparison : ℕ → Type
  | le : Comparison 2

def valuedLanguage : Language where
  Functions := ringFunc
  Relations := Comparison

variable {K L G A : Type*} [Field K] [Field L] [Algebra K L] [Field A]
  [LinearOrderedCommGroupWithZero G] {v : Valuation K G} {w : Valuation L G}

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

def Elementary (v : Valuation K G) (w : Valuation L G) : Prop :=
  let _ := structureOf v
  let _ := structureOf w
  ∃ e : K ↪ₑ[valuedLanguage] L, ⇑e = algebraMap K L

abbrev plusSym : valuedLanguage.Functions 2 := ringFunc.add
abbrev timesSym : valuedLanguage.Functions 2 := ringFunc.mul
abbrev cmpSym : valuedLanguage.Relations 2 := Comparison.le

open scoped Classical in
def guardF {T : Type*} (b : Prop) (φ : valuedLanguage.Formula T) : valuedLanguage.Formula T :=
  if b then φ else ⊤

omit [Field A] in
theorem guard_realize {T : Type*} [valuedLanguage.Structure A] (b : Prop)
    (φ : valuedLanguage.Formula T) (x : T → A) :
    (guardF b φ).Realize x ↔ (b → φ.Realize x) := by
  by_cases hb : b <;> simp [guardF,hb]

def diagram (w : Valuation L G) (K : Type*) [Field K] [Algebra K L] (t : Finset L) :
    valuedLanguage.Formula (K ⊕ ↥t) :=
  let a := algebraMap K L
  let x : t → valuedLanguage.Term (K ⊕ ↥t) := fun i => var (.inr i)
  Formula.iInf fun i : t => Formula.iInf fun j : t => Formula.iInf fun k : t =>
    guardF (a (Function.invFun a i.val) = i.val)
      ((x i).equal (var (.inl (Function.invFun a i.val)))) ⊓
    guardF (i.val + j.val = k.val) ((plusSym.apply₂ (x i) (x j)).equal (x k)) ⊓
    guardF (i.val * j.val = k.val) ((timesSym.apply₂ (x i) (x j)).equal (x k)) ⊓
    guardF (w i.val ≤ w j.val) (cmpSym.formula₂ (x i) (x j)) ⊓
    guardF (w i.val < w j.val) (cmpSym.formula₂ (x j) (x i)).not

theorem diagram_iff (w : Valuation L G) (t : Finset L) (u : Valuation A G)
    (a : K → A) (z : t → A) :
    let _ := structureOf u
    (diagram w K t).Realize (Sum.elim a z) ↔
      ∀ i j k : t, (((((algebraMap K L (Function.invFun (algebraMap K L) i.val) = i.val) →
        z i = a (Function.invFun (algebraMap K L) i.val)) ∧
      (i.val + j.val = k.val → z i + z j = z k)) ∧
      (i.val * j.val = k.val → z i * z j = z k)) ∧
      (w i.val ≤ w j.val → u (z i) ≤ u (z j))) ∧
      (w i.val < w j.val → ¬ u (z j) ≤ u (z i)) := by
  let _ := structureOf u
  simp only [diagram,Formula.realize_iInf,Formula.realize_inf,guard_realize,
    Formula.realize_equal, Formula.realize_not,Formula.realize_rel₂]
  rfl

theorem Elementary.finite (el : Elementary v w) (t : Finset L) :
    ∃ f : L → K, (∀ a, algebraMap K L a ∈ t → f (algebraMap K L a) = a) ∧
      ∀ x ∈ t, ∀ y ∈ t, (x+y ∈ t → f (x+y) = f x + f y) ∧
        (x*y ∈ t → f (x*y) = f x * f y) ∧
        (w x ≤ w y → v (f x) ≤ v (f y)) ∧ (w x < w y → v (f x) < v (f y)) := by
  classical
  let _ := structureOf v
  let _ := structureOf w
  obtain ⟨e,he⟩ := el
  have eq := e.map_formula ((diagram w K t).iExs t) id
  rw [he,Function.comp_id,Formula.realize_iExs,Formula.realize_iExs] at eq
  obtain ⟨z,hz⟩ := eq.mp ⟨Subtype.val,(diagram_iff w t w _ _).mpr (by
    intro i j k
    exact ⟨⟨⟨⟨Eq.symm,id⟩,id⟩,id⟩,fun h => h.not_ge⟩)⟩
  have ok := (diagram_iff w t v id z).mp hz
  let f (x : L) := if h : x ∈ t then z ⟨x,h⟩ else 0
  have ev (x : L) (h : x ∈ t) : f x = z ⟨x,h⟩ := dite_eq_left h
  refine ⟨f,?_,?_⟩
  · intro a ha
    let i : t := ⟨algebraMap K L a,ha⟩
    have k := (ok i i i).1.1.1.1
    have inv : Function.invFun (algebraMap K L) i.val = a :=
      Function.leftInverse_invFun (algebraMap K L).injective _
    rw [ev _ ha]
    rw [inv] at k
    exact k rfl
  intro x hx y hy
  let i : t := ⟨x,hx⟩
  let j : t := ⟨y,hy⟩
  rw [ev _ hx,ev _ hy]
  refine ⟨fun h => ?_,fun h => ?_,(ok i j i).1.2,fun h => lt_of_not_ge ((ok i j i).2 h)⟩
  · rw [ev _ h]; exact ((ok i j ⟨_,h⟩).1.1.1.2 rfl).symm
  · rw [ev _ h]; exact ((ok i j ⟨_,h⟩).1.1.2 rfl).symm

theorem Elementary.samples (el : Elementary v w) (ev : ∀ a, w (algebraMap K L a) = v a) :
    ∃ σ : Finset L → L → K, Samples v w atTop σ := by
  classical
  choose f hf using el.finite
  have h (x y : L) : ∀ᶠ t in (atTop : Filter (Finset L)),
      (w x ≤ w y → v (f t x) ≤ v (f t y)) ∧ (w x < w y → v (f t x) < v (f t y)) := by
    filter_upwards [eventually_finset_mem_atTop x,eventually_finset_mem_atTop y] with t hx hy
    exact ((hf t).2 _ hx _ hy).2.2
  refine ⟨f,ev,fun a => ?_,fun x y => ?_,fun x y => ?_,fun x y => ⟨fun hxy =>
    (h x y).mono fun _ k => k.1 hxy,?_⟩,fun x y hxy => (h x y).mono fun _ k => k.2 hxy⟩
  · exact (eventually_finset_mem_atTop _).mono fun t ht => (hf t).1 a ht
  · filter_upwards [eventually_finset_mem_atTop x,eventually_finset_mem_atTop y,
      eventually_finset_mem_atTop (x+y)] with t hx hy hz
    exact ((hf t).2 _ hx _ hy).1 hz
  · filter_upwards [eventually_finset_mem_atTop x,eventually_finset_mem_atTop y,
      eventually_finset_mem_atTop (x*y)] with t hx hy hz
    exact ((hf t).2 _ hx _ hy).2.1 hz
  · intro he
    obtain ⟨t,ht,ht'⟩ := (he.and (h y x)).exists
    exact le_of_not_gt fun hh => (ht'.2 hh).not_ge ht

theorem local_retraction (hm : MaximalField v) (el : Elementary v w)
    (ev : ∀ a, w (algebraMap K L a) = v a) (p : ℕ) [Fact p.Prime] [CharP K p]
    (D V : Submodule K L) [Module.Finite K D] [Module.Finite K V]
    (h1 : (1 : L) ∈ D) (hd : D ≤ V) (hf : ∀ z ∈ D, z ^ p ∈ V) :
    ∃ f : L →ₗ[K] K, f 1 = 1 ∧ (∀ z ∈ V, v (f z) ≤ w z) ∧
      ∀ z ∈ D, f (z ^ p) = (f z)^p := by
  obtain ⟨σ,hs⟩ := el.samples ev
  exact hs.exp_retract hm.spherical.cuts p D V h1 hd hf

theorem frobenius_separation (hm : MaximalField v) (el : Elementary v w)
    (ev : ∀ a, w (algebraMap K L a) = v a) (p : ℕ) [Fact p.Prime] [CharP K p]
    {I : Type} [Fintype I] {b : I → L} (hb : Sep v (⇑w) b) :
    Sep v (⇑w) (fun i => b i ^ p) := by
  have : CharP L p := (Algebra.charP_iff K L p).mp inferInstance
  obtain ⟨σ,hs⟩ := el.samples ev
  exact hs.frobenius_sep hm.spherical.cuts p hb

end ValuedImages
