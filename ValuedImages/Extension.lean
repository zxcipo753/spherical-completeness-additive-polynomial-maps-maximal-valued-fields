module

public import ValuedImages.Basis
public import Mathlib.Data.Matrix.Mul

@[expose] public section
noncomputable section
namespace ValuedImages
open Submodule

variable {K G M : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  [AddCommGroup M] [Module K M] {v : Valuation K G} {w : M → G}
  {I : Type} [Fintype I] {b : I → M}

theorem Sep.interpolation (sb : Sep v w b) (s : Space v w) (hc : CompleteCuts v)
    (V : Submodule K M) [Module.Finite K V] (hb : ∀ i, b i ∈ V) :
    ∃ H : (I → K) → M →ₗ[K] K, (∀ y i, H y (b i) = y i) ∧
      ∀ y y' r, (∀ i, v (y i - y' i) ≤ r * w (b i)) →
        ∀ z ∈ V, v (H y z - H y' z) ≤ r * w z := by
  classical
  obtain ⟨J,_,d,sd,inc,hd⟩ := sb.extend s hc V hb
  choose f hf using fun i => inc (Set.mem_range_self (f := b) i)
  have hi : Function.Injective f := fun i j e =>
    (sb.independent s).injective (by rw [←hf i,←hf j,e])
  choose H h using fun y : I → K => sd.assign s (Function.extend f y 0)
  refine ⟨H,fun y i => ?_, ?_⟩
  · rw [← hf i,h,hi.extend_apply]
  intro y t r hr z hz
  apply sd.bound (H y - H t) _ (hd.symm ▸ hz)
  intro j
  rw [LinearMap.sub_apply,h,h]
  by_cases e : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := e
    rw [hi.extend_apply,hi.extend_apply,hf]
    exact hr i
  · rw [Function.extend_apply' _ _ _ e, Function.extend_apply' _ _ _ e]
    simp

variable {J : Type} [Fintype J] {g : J → G}

theorem weight_space (v : Valuation K G) (hg : ∀ j, 0 < g j) :
    Space v (weight v g) := by
  refine ⟨fun x => ⟨fun h => ?_,fun e => e.symm ▸ weight_zero v g⟩,weight_sub v g,?_⟩
  · funext j
    have e := weight_bound v g x j
    rw [h] at e
    exact v.zero_iff.mp ((mul_eq_zero.mp (le_antisymm e zero_le)).resolve_right (hg j).ne')
  · intro a x
    apply le_antisymm
    · apply weight_le.mpr
      intro j
      rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (weight_bound v g x j) zero_le
    · cases isEmpty_or_nonempty J with
      | inl h => simp only [show ∀ y : J → K, y = 0 from fun y => Subsingleton.elim _ _, weight_zero,mul_zero,le_refl]
      | inr h =>
        obtain ⟨j,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i => v (x i) * g i)
        have k := weight_bound v g (a • x) j
        rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc] at k
        unfold weight
        rw [e]
        exact k

theorem weighted_inverse [DecidableEq I] (hc : CompleteCuts v)
    (A : Matrix I J K) (β : I → G) (hp : ∀ i, 0 < β i) (hg : ∀ j, 0 < g j)
    (h : ∀ u : I → K, weight v g (∑ i, u i • A i) = weight v β u) :
    ∃ B : Matrix J I K, A * B = 1 ∧ ∀ j i, v (B j i) * β i ≤ g j := by
  classical
  have unit (D : Type) [Fintype D] [DecidableEq D] (d : D → G) (i : D) :
      weight v d (Pi.single i (1 : K)) = d i := by
    apply le_antisymm (weight_le.mpr ?_)
    · simpa using weight_bound v d (Pi.single i 1) i
    intro j
    by_cases e : j = i
    · simp [e]
    · simp [e]
  have row (i : I) : weight v g (A i) = β i := by
    have e := h (Pi.single i 1)
    rw [unit] at e
    simp [Pi.single_apply,ite_smul] at e
    rw [Fintype.sum_ite_eq' i (fun j => A j)] at e
    exact e
  have s := weight_space v hg
  have sep : Sep v (weight v g) (fun i => A i) := by
    refine ⟨fun i hi => (hp i).ne' ((row i).symm.trans ((s.zero _).mpr hi)), ?_⟩
    intro u i
    rw [h,row]
    exact weight_bound v β u i
  obtain ⟨H,hh,hb⟩ := sep.interpolation s hc ⊤ (by simp)
  let f (i : I) := H (Pi.single i 1) - H 0
  let e (j : J) : J → K := Pi.single j (1 : K)
  refine ⟨Matrix.of (fun j i => f i (e j)),?_,?_⟩
  · ext k i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have dec : ∑ j, A k j • e j = A k := by
      funext l
      simp [e,Finset.sum_apply,Pi.single_apply]
    have eq := congrArg (f i) dec
    simp only [map_sum, map_smul, smul_eq_mul] at eq
    change ∑ j, A k j * f i (e j) = _
    rw [eq]
    simp [f,hh,Pi.single_apply]
  · intro j i
    have h1 : ∀ k, v ((Pi.single i 1 : I → K) k - (0 : I → K) k) ≤
        (β i)⁻¹ * weight v g (A k) := by
      intro k
      by_cases hki : k = i
      · simp [hki,row,(hp i).ne']
      · simp [hki]
    have t := hb _ _ _ h1 (e j) (by simp)
    rw [show weight v g (e j) = g j from unit J g j, mul_comm] at t
    exact (le_div_iff₀ (hp i)).mp (by rw [div_eq_mul_inv]; exact t)

end ValuedImages
