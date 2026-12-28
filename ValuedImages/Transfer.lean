module

public import ValuedImages.Extension
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section
noncomputable section
namespace ValuedImages
open Filter Submodule
variable {K L G α : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G} {w : Valuation L G} {I : Type} [Fintype I]

/-- Finite portions of the valued field diagram, realized along a filter. -/
structure Samples (v : Valuation K G) (w : Valuation L G) (l : Filter α) (σ : α → L → K) : Prop where
  base : ∀ a, w (algebraMap K L a) = v a
  fix : ∀ a, ∀ᶠ t in l, σ t (algebraMap K L a) = a
  add : ∀ x y, ∀ᶠ t in l, σ t (x+y) = σ t x + σ t y
  mul : ∀ x y, ∀ᶠ t in l, σ t (x*y) = σ t x * σ t y
  compare : ∀ x y, w x ≤ w y ↔ ∀ᶠ t in l, v (σ t x) ≤ v (σ t y)
  strict : ∀ x y, w x < w y → ∀ᶠ t in l, v (σ t x) < v (σ t y)

variable {l : Filter α} {σ : α → L → K} (s : Samples v w l σ)
include s

theorem Samples.space : Space v (⇑w) (K := K) := by
  refine ⟨fun _ => w.zero_iff, w.map_sub,fun a x => ?_⟩
  rw [Algebra.smul_def,map_mul,s.base]

theorem Samples.pow (x : L) (n : ℕ) : ∀ᶠ t in l, σ t (x^n) = (σ t x)^n := by
  induction n with
  | zero => simpa using s.fix 1
  | succ n ih =>
    filter_upwards [ih,s.mul (x^n) x] with t h e
    rw [pow_succ,e,h,pow_succ]

theorem Samples.sum (f : I → L) :
    ∀ᶠ t in l, σ t (∑ i, f i) = ∑ i, σ t (f i) := by
  classical
  suffices ∀ u : Finset I, ∀ᶠ t in l, σ t (∑ i ∈ u, f i) = ∑ i ∈ u, σ t (f i) from this _
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using s.fix 0
  | @insert i u hi ih =>
    filter_upwards [ih,s.add (f i) (∑ j ∈ u, f j)] with t h e
    rw [Finset.sum_insert hi,Finset.sum_insert hi,e,h]

theorem Samples.smul (a : K) (x : L) :
    ∀ᶠ t in l, σ t (a • x) = a * σ t x := by
  filter_upwards [s.fix a,s.mul (algebraMap K L a) x] with t h e
  rw [Algebra.smul_def,e,h]

theorem Samples.equal {x : L} {r : G} (hr : r ∈ Set.range v) (hx : w x = r) :
    ∀ᶠ t in l, v (σ t x) = r := by
  obtain ⟨a,rfl⟩ := hr
  have e := hx.trans (s.base a).symm
  filter_upwards [s.fix a,(s.compare _ _).mp e.le,(s.compare _ _).mp e.ge] with t h h₁ h₂
  rw [le_antisymm h₁ h₂,h]

theorem Samples.below {x : L} {r : G} (hr : r ∈ Set.range v) (hx : w x < r) :
    ∀ᶠ t in l, v (σ t x) < r := by
  obtain ⟨a,rfl⟩ := hr
  filter_upwards [s.fix a,s.strict _ _ (hx.trans_eq (s.base a).symm)] with t h e
  rwa [h] at e

theorem Samples.transfer {p : ℕ} (d : I → K)
    (h : ∀ (a : I → K) i, v ((a i)^p * d i) ≤ v (∑ j, (a j)^p * d j))
    (x : I → L) (i : I) :
    w ((x i)^p * algebraMap K L (d i)) ≤ w (∑ j, (x j)^p * algebraMap K L (d j)) := by
  let f (j : I) := x j ^ p * algebraMap K L (d j)
  have eq : ∀ᶠ t in l, ∀ j, σ t (f j) = (σ t (x j))^p * d j := by
    apply eventually_all.mpr
    intro j
    filter_upwards [s.mul (x j ^ p) (algebraMap K L (d j)),s.fix (d j),s.pow (x j) p]
      with t hm hf hp
    unfold f
    rw [hm,hf,hp]
  apply (s.compare _ _).mpr
  filter_upwards [eq,s.sum f] with t ht he
  change v (σ t (f i)) ≤ v (σ t (∑ j, f j))
  simp only [he,ht]
  exact h (fun j => σ t (x j)) i

omit s in
theorem scalar_basis (ht : CompleteCuts (w.comap (algebraMap K L))) (c : I → L) :
    ∃ (J : Type) (_ : Fintype J) (d : J → L) (a : I → J → K),
      (∀ i, ∑ j, algebraMap K L (a i j) * d j = c i) ∧
      ∀ (u : J → K) j, w (algebraMap K L (u j) * d j) ≤
        w (∑ k, algebraMap K L (u k) * d k) := by
  let t := w.comap (algebraMap K L)
  have st : Space t (⇑w) := by
    refine ⟨fun _ => w.zero_iff,w.map_sub,fun a x => ?_⟩
    rw [Algebra.smul_def,map_mul]; rfl
  have empty : Sep t (⇑w) (fun i : Empty => i.elim) :=
    ⟨fun i => i.elim,fun _ i => i.elim⟩
  let V := span K (Set.range c)
  have : Module.Finite K V := Module.Finite.iff_fg.mpr (fg_def.mpr ⟨_,Set.finite_range c,rfl⟩)
  obtain ⟨J,f,d,sd,_,hd⟩ := empty.extend st ht V (fun i => i.elim)
  have he (i : I) : c i ∈ span K (Set.range d) := hd.symm ▸ subset_span (Set.mem_range_self i)
  choose a ha using fun i => (mem_span_range_iff_exists_fun K).mp (he i)
  refine ⟨J,f,d,a,?_,?_⟩
  · intro i
    simpa only [Algebra.smul_def] using ha i
  · intro u j
    rw [map_mul]
    simpa only [Algebra.smul_def,t,Valuation.comap_apply] using sd.2 u j

omit s in
theorem power_basis (hc : CompleteCuts v) (p : ℕ) [Fact p.Prime] [CharP K p] (c : I → K) :
    ∃ (J : Type) (_ : Fintype J) (d : J → K) (a : I → J → K),
      (∀ i, ∑ j, a i j ^ p * d j = c i) ∧
      ∀ (u : J → K) j, v (u j ^ p * d j) ≤ v (∑ k, u k ^ p * d k) := by
  let φ := frobenius K p
  let t := v.comap φ
  have ht : CompleteCuts t := by
    intro C hn hr
    refine hc C hn (fun B hB => ⟨(hr _ hB).1,?_⟩)
    intro a ha b hb x hx
    apply (hr _ hB).2 a ha b hb x
    change v ((x-a)^p) ≤ v ((b-a)^p)
    rw [map_pow,map_pow]
    exact pow_le_pow_left₀ zero_le hx _
  let alg : Algebra K K := φ.toAlgebra
  exact scalar_basis (K := K) (w := v) ht c

theorem Samples.frobenius_sep (hc : CompleteCuts v) (p : ℕ) [Fact p.Prime]
    [CharP K p] [CharP L p] {b : I → L} (sb : Sep v (⇑w) b) :
    Sep v (⇑w) (fun i => b i ^ p) := by
  refine ⟨fun i => pow_ne_zero _ (sb.1 i),?_⟩
  intro c i
  obtain ⟨J,f,d,a,ha,hd⟩ := power_basis hc p c
  let x (j : J) := ∑ k, a k j • b k
  have e : ∑ j, x j ^ p * algebraMap K L (d j) = ∑ k, c k • b k ^ p := by
    simp only [x,sum_pow_char,Algebra.smul_def,mul_pow,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [←ha k,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_pow,mul_right_comm]
  rw [←e,←s.base,←map_mul,←ha i,map_sum,Finset.sum_mul]
  apply w.map_sum_le
  intro j _
  apply le_trans _ (s.transfer d hd x j)
  simp only [map_mul,map_pow,s.base]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by rw [←mul_pow]; exact pow_le_pow_left₀ zero_le (sb.2 (fun k => a k j) i) p) zero_le

end ValuedImages
