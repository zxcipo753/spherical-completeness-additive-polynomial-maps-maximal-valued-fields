module

public import ValuedImages.Ultra

@[expose] public section
noncomputable section
namespace ValuedImages
open Submodule Filter

variable {K L G I α : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero G] {v : Valuation K G} {w : Valuation L G}
  {l : Filter α} {σ : α → L → K}

theorem Samples.exp_retract [l.NeBot] (s : Samples v w l σ) (hc : CompleteCuts v)
    (p : ℕ) [ch : ExpChar K p] (D V : Submodule K L) [Module.Finite K D] [Module.Finite K V]
    (h1 : (1 : L) ∈ D) (hd : D ≤ V) (hf : ∀ z ∈ D, z ^ p ∈ V) :
    ∃ f : L →ₗ[K] K, f 1 = 1 ∧ (∀ z ∈ V, v (f z) ≤ w z) ∧
      ∀ z ∈ D, f (z ^ p) = (f z)^p := by
  cases ch with
  | zero =>
    have one : Sep v (⇑w) (fun _ : Unit => (1 : L)) := by
      refine ⟨fun _ => one_ne_zero,fun a i => ?_⟩
      cases i
      simp [s.space.scale]
    obtain ⟨H,hh,h⟩ := one.interpolation s.space hc V (fun _ => hd h1)
    refine ⟨H 1 - H 0,by simp [show ∀ y, H y 1 = y () from fun y => hh y ()],?_,by simp⟩
    intro z hz
    simpa using h 1 0 1 (by simp) z hz
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have : CharP L p := (Algebra.charP_iff K L p).mp inferInstance
    exact s.retraction hc p D V h1 hd hf

def towerSpace (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (p h : ℕ) (x : I → A) : Submodule K A :=
  span K (insert 1 (Set.range fun t : I × Fin (h+1) => x t.1 ^ (p ^ t.2.val)))

def Affine (K : Type*) [Field K] (I : Type*) (p h : ℕ) : Submodule K ((I → K) → K) :=
  towerSpace K p h (fun i (x : I → K) => x i)

section Tower
variable {A : Type*} [CommRing A] [Algebra K A] {p h : ℕ} {x : I → A}

theorem tower_one : (1 : A) ∈ towerSpace K p h x := subset_span (Set.mem_insert ..)

theorem tower_power (i : I) {j : ℕ} (hj : j ≤ h) : x i ^ (p ^ j) ∈ towerSpace K p h x :=
  subset_span (Set.mem_insert_of_mem _ ⟨(i,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩)

theorem tower_mono {k : ℕ} (hk : h ≤ k) : towerSpace K p h x ≤ towerSpace K p k x := by
  apply span_le.mpr
  rintro _ (rfl|⟨⟨i,j⟩,rfl⟩)
  · exact tower_one
  · exact tower_power i (le_trans (Nat.le_of_lt_succ j.isLt) hk)

theorem tower_next [ExpChar A p] {z : A} (hz : z ∈ towerSpace K p h x) :
    z ^ p ∈ towerSpace K p (h+1) x := by
  induction hz using span_induction with
  | mem z hz =>
    rcases hz with rfl|⟨⟨i,j⟩,rfl⟩
    · rw [one_pow]; exact tower_one
    · simpa only [pow_succ p j.val,pow_mul] using
        (tower_power (K := K) (x := x) (p := p) (h := h+1) i j.isLt)
  | zero => rw [zero_pow (expChar_ne_zero A p)]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_pow_expChar]; exact add_mem ha hb
  | smul a b _ hb =>
    rw [Algebra.smul_def,mul_pow,←map_pow,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ hb

instance finiteTower [Finite I] : Module.Finite K (towerSpace K p h x) :=
  Module.Finite.iff_fg.mpr (fg_span ((Set.finite_range _).insert _))

end Tower

theorem affine_const (a : K) (p h : ℕ) : (fun _ : I → K => a) ∈ Affine K I p h := by
  have he : (fun _ : I → K => a) = a • (1 : (I → K) → K) := by ext; simp
  rw [he]
  exact (Affine K I p h).smul_mem _ tower_one

theorem affine_power (i : I) {p h j : ℕ} (hj : j ≤ h) :
    (fun x : I → K => x i ^ (p ^ j)) ∈ Affine K I p h :=
  tower_power (K := K) (x := fun i (x : I → K) => x i) (p := p) i hj

theorem affine_var (i : I) (p h : ℕ) : (fun x : I → K => x i) ∈ Affine K I p h := by
  simpa using affine_power (K := K) (p := p) i (Nat.zero_le h)

theorem affine_mono {p h k : ℕ} (hk : h ≤ k) : Affine K I p h ≤ Affine K I p k :=
  tower_mono hk

theorem descend [Finite I] (s : Spherical v) (p h : ℕ) [ExpChar K p] (U : Ultrafilter α)
    (u : α → I → K) :
    ∃ x : I → K, ∀ g ∈ Affine K I p h, ∀ᶠ t in (U : Filter α), v (g x) ≤ v (g (u t)) := by
  let ξ (i : I) : Ultra U K := Germ.ofFun (fun t => u t i)
  let D := towerSpace K p h ξ
  let V := towerSpace K p (h+1) ξ
  have : ExpChar (Ultra U K) p :=
    expChar_of_injective_ringHom (algebraMap K (Ultra U K)).injective p
  obtain ⟨σ,hs⟩ := ultraSamples U v
  obtain ⟨f,h1,hv,hf⟩ := hs.exp_retract (diag_sc U s) p D V tower_one
    (tower_mono (Nat.le_succ _)) (fun _ hz => tower_next hz)
  let x (i : I) := f (ξ i)
  let ev (g : (I → K) → K) : Ultra U K := Germ.ofFun (fun t => g (u t))
  have hp (i : I) (j : ℕ) (hj : j ≤ h) : f (ξ i ^ (p ^ j)) = x i ^ (p ^ j) := by
    induction j with
    | zero => simp [x]
    | succ j ih =>
      rw [pow_succ,pow_mul,pow_mul,hf _ (tower_power i (Nat.le_of_succ_le hj)),
        ih (Nat.le_of_succ_le hj)]
  refine ⟨x,fun g hg => ?_⟩
  have he : ev g ∈ D ∧ f (ev g) = g x := by
    induction hg using span_induction with
    | mem g hg =>
      rcases hg with rfl|⟨⟨i,j⟩,rfl⟩
      · exact ⟨tower_one,h1⟩
      · exact ⟨tower_power (x := ξ) (p := p) i (Nat.le_of_lt_succ j.isLt),
          hp i _ (Nat.le_of_lt_succ j.isLt)⟩
    | zero => exact ⟨D.zero_mem,map_zero f⟩
    | add a b _ _ ha hb =>
      refine ⟨D.add_mem ha.1 hb.1,?_⟩
      change f (ev a + ev b) = a x + b x
      rw [map_add,ha.2,hb.2]
    | smul a b _ hb =>
      refine ⟨D.smul_mem a hb.1,?_⟩
      change f (a • ev b) = a • b x
      rw [map_smul,hb.2]
  have hh := hv (ev g) (tower_mono (Nat.le_succ _) he.1)
  rw [he.2,diagVal] at hh
  exact Germ.coe_le.mp hh

end ValuedImages
