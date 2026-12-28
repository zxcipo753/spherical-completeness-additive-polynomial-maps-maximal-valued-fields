module

public import ValuedImages.Contraction
public import ValuedImages.Residue

@[expose] public section
noncomputable section
namespace ValuedImages
open Filter Submodule

variable {K L G α : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G} {w : Valuation L G} {I : Type} [Fintype I]
  {l : Filter α} {σ : α → L → K}

theorem ratio_lt {r : G} (hr : 0 < r) {g : I → G} (hg : ∀ i, 0 < g i) {x : I → K} :
    weight v (fun i => (g i)⁻¹) x < r ↔ ∀ i, v (x i) < r * g i := by
  rw [weight,Finset.sup_lt_iff (show ⊥ < r from bot_le.trans_lt hr)]
  simp [mul_inv_lt_iff₀, hg]

theorem interpolation_lt (s : Space v (⇑w)) (hc : CompleteCuts v)
    (V : Submodule K L) [Module.Finite K V] {b : I → L} (sb : Sep v (⇑w) b)
    (hb : ∀ i, b i ∈ V) :
    ∃ H : (I → K) → L →ₗ[K] K, (∀ y i, H y (b i) = y i) ∧
      ∀ y y' r, 0 < r → (∀ i, v (y i - y' i) < r * w (b i)) →
        ∀ z ∈ V, z ≠ 0 → v (H y z - H y' z) < r * w z := by
  obtain ⟨H,hH,h⟩ := sb.interpolation s hc V hb
  refine ⟨H,hH,?_⟩
  intro y y' r hr hy z hz hn
  have hg : ∀ i, 0 < w (b i) := fun i => w.pos_iff.mpr (sb.1 i)
  have k := (ratio_lt (v := v) hr (g := fun i => w (b i)) hg (x := y-y')).mpr hy
  refine lt_of_le_of_lt (h y y' _ ?_ z hz) (mul_lt_mul_of_pos_right k (w.pos_iff.mpr hn))
  intro i
  exact (mul_inv_le_iff₀ (hg i)).mp (weight_bound v (fun j => (w (b j))⁻¹) (y-y') i)

theorem correction (s : Space v (⇑w)) (hc : CompleteCuts v)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (V : Submodule K L) [Module.Finite K V] (b : I → L) (hn : ∀ i, b i ≠ 0)
    (hb : ∀ i, b i ∈ V) (hf : ∀ i, b i ^ p ∈ V)
    (sf : Sep v (⇑w) (fun i => b i ^ p))
    (e : I → K) (he : ∀ i, v (e i) < w (b i ^ p)) :
    ∃ f : L →ₗ[K] K, (∀ z ∈ V, z ≠ 0 → v (f z) < w z) ∧
      ∀ i, f (b i ^ p) = e i + f (b i)^p := by
  obtain ⟨H,hH,h⟩ := interpolation_lt s hc V sf hf
  let g (i : I) := w (b i)
  let d (i : I) := (g i)⁻¹
  have hg : ∀ i, 0 < g i := fun i => w.pos_iff.mpr (hn i)
  have hd : ∀ i, 0 < d i := fun i => inv_pos.mpr (hg i)
  let R := weight v d
  let E (x : I → K) (i : I) := e i + (x i)^p
  let F (x : I → K) := H (E x) - H 0
  let T (x : I → K) (i : I) := F x (b i)
  have bound (x : I → K) (hx : R x < 1) (z : L) (hz : z ∈ V) (nz : z ≠ 0) :
      v (F x z) < w z := by
    have he' : ∀ i, v (E x i - (0 : I → K) i) < 1 * w (b i ^ p) := by
      intro i
      rw [Pi.zero_apply,sub_zero,one_mul]
      apply v.map_add_lt (he i)
      rw [map_pow,map_pow]
      have k := (ratio_lt zero_lt_one hg).mp hx i
      rw [one_mul] at k
      exact pow_lt_pow_left₀ k zero_le hp.out.ne_zero
    simpa [F] using h _ _ _ zero_lt_one he' z hz nz
  have into (x : I → K) (hx : R x < 1) : R (T x) < 1 := by
    apply (ratio_lt zero_lt_one hg).mpr
    intro i
    rw [one_mul]
    exact bound x hx _ (hb i) (hn i)
  have st := weight_space v hd
  have strict (x y : I → K) (hx : R x < 1) (hy : R y < 1) (ne : x ≠ y) :
      R (T x - T y) < R (x-y) := by
    have hr : 0 < R (x-y) := lt_of_le_of_ne zero_le (Ne.symm (mt (st.zero _).mp (sub_ne_zero.mpr ne)))
    have hk : R (x-y) < 1 := (st.sub x y).trans_lt (max_lt hx hy)
    have hpow : R (x-y)^p < R (x-y) := by
      simpa using pow_lt_pow_right_of_lt_one₀ hr hk hp.out.one_lt
    have hh : ∀ i, v (E x i - E y i) < R (x-y) * w (b i ^ p) := by
      intro i
      simp only [E,add_sub_add_left_eq_sub,←sub_pow_char,map_pow]
      have a : v (x i - y i) ≤ R (x-y) * g i :=
        (mul_inv_le_iff₀ (hg i)).mp (weight_bound v d (x-y) i)
      apply lt_of_le_of_lt (pow_le_pow_left₀ zero_le a p)
      rw [mul_pow]
      exact mul_lt_mul_of_pos_right hpow (pow_pos (hg i) _)
    apply (ratio_lt hr hg).mpr
    intro i
    simp only [T,F,Pi.sub_apply,LinearMap.sub_apply,sub_sub_sub_cancel_right]
    exact h _ _ _ hr hh _ (hb i) (hn i)
  obtain ⟨x,hx,eq⟩ := st.fixed (hc.weighted d) T into strict
  refine ⟨F x,bound x hx,fun i => ?_⟩
  have hi : F x (b i) = x i := congrFun eq i
  rw [hi]
  simp [F,hH,E]

variable (s : Samples v w l σ) [l.NeBot]
include s

theorem Samples.retraction (hc : CompleteCuts v) (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] [CharP L p] (D V : Submodule K L) [Module.Finite K D] [Module.Finite K V]
    (h1 : (1 : L) ∈ D) (hd : D ≤ V) (hf : ∀ z ∈ D, z ^ p ∈ V) :
    ∃ f : L →ₗ[K] K, f 1 = 1 ∧ (∀ z ∈ V, v (f z) ≤ w z) ∧
      ∀ z ∈ D, f (z ^ p) = (f z)^p := by
  have one : Sep v (⇑w) (fun _ : Unit => (1 : L)) := by
    refine ⟨fun _ => one_ne_zero,fun a i => ?_⟩
    cases i
    simp [s.space.scale]
  obtain ⟨I,_,b,sb,inc,hb⟩ := one.extend s.space hc D (fun _ => h1)
  have hm (i : I) : b i ∈ D := hb ▸ subset_span (Set.mem_range_self i)
  have hV (i : I) := hd (hm i)
  have hF (i : I) := hf _ (hm i)
  obtain ⟨f,hf1,hfv,he⟩ := s.initial hc p V (hd h1) b sb.1 hV hF
  obtain ⟨u,hu,eq⟩ := correction s.space hc p V b sb.1 hV hF (s.frobenius_sep hc p sb)
    (fun i => (f (b i))^p - f (b i ^ p)) he
  have h (i : I) : (f+u) (b i ^ p) = ((f+u) (b i))^p := by
    simp only [LinearMap.add_apply,eq,add_pow_char]
    abel
  refine ⟨f+u,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := inc (Set.mem_range_self ())
    change b i = 1 at hi
    have e := eq i
    rw [hi,one_pow,hf1,one_pow,sub_self,zero_add] at e
    have small := hu 1 (hd h1) one_ne_zero
    rw [w.map_one] at small
    have hz : u 1 = 0 := by
      by_contra ne
      have t := pow_lt_pow_right_of_lt_one₀ (v.pos_iff.mpr ne) small hp.out.one_lt
      rw [←map_pow,←e,pow_one] at t
      exact lt_irrefl _ t
    rw [LinearMap.add_apply,hf1,hz,add_zero]
  · intro z hz
    by_cases e : z = 0
    · simp [e]
    exact v.map_add_le (hfv z hz) (hu z hz e).le
  · intro z hz
    obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun K).mp (hb.symm ▸ hz)
    rw [sum_pow_char,map_sum,map_sum,sum_pow_char]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (a i • b i)^p = (a i)^p • (b i ^ p) by
      rw [Algebra.smul_def,Algebra.smul_def,mul_pow,map_pow]]
    rw [map_smul,h,map_smul,smul_eq_mul,smul_eq_mul,mul_pow]

end ValuedImages
