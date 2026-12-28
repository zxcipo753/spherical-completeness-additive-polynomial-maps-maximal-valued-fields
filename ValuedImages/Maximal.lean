module

public import ValuedImages.Cluster

@[expose] public section
noncomputable section
namespace ValuedImages
open Filter
universe u
variable {K : Type u} {G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G}

theorem MaximalField.best_in_extension (hm : MaximalField v)
    {E : Type u} [Field E] {H : Type*} [LinearOrderedCommGroupWithZero H]
    {t : Valuation E H} (ι : K →+* E) (he : v.IsEquiv (t.comap ι)) (x : E) :
    ∃ a : K, ∀ b : K, t (x - ι a) ≤ t (x - ι b) := by
  let L := AlgebraicClosure E
  let j := algebraMap E L
  let alg : Algebra K L := (j.comp ι).toAlgebra
  obtain ⟨A,ha⟩ := extend_valuation t j
  have e : v.IsEquiv (A.valuation.comap (algebraMap K L)) :=
    fun a b => (he a b).trans (ha (ι a) (ι b))
  obtain ⟨a,hh⟩ := cluster_base hm e (j x)
  refine ⟨a,fun b => (ha _ _).mpr ?_⟩
  rw [Valuation.comap_apply,Valuation.comap_apply,map_sub j,map_sub j]
  exact hh b

theorem MaximalField.spherical (hm : MaximalField v) : Spherical v := by
  classical
  intro C hn hc
  have fin (t : Finset C) : ∃ y, ∀ i ∈ t, y ∈ i.val := by
    obtain ⟨y,_,hy⟩ := nest_finite hn (Set.univ_nonempty (α := K)) (by
      intro B hB
      obtain ⟨a,r,rfl⟩ := hc B hB
      exact ⟨a,Set.mem_univ _,by simp⟩) t
    exact ⟨y,hy⟩
  choose u hu using fin
  let U := Ultrafilter.of (atTop : Filter (Finset C))
  let ι := algebraMap K (Ultra U K)
  let ξ : Ultra U K := Germ.ofFun u
  have e : v.IsEquiv ((ultraVal U v).comap ι) := fun a b => (diag_le U v a b).symm
  obtain ⟨a,ha⟩ := hm.best_in_extension ι e ξ
  refine ⟨a,fun B hb => ?_⟩
  obtain ⟨c,r,eq⟩ := hc _ hb
  have ev : ∀ᶠ t in (U : Filter (Finset C)), v (u t - c) ≤ v r := by
    filter_upwards [(eventually_finset_mem_atTop (⟨B,hb⟩ : C)).filter_mono
      (Ultrafilter.of_le _)] with t ht
    have h : u t ∈ B := hu _ _ ht
    rwa [eq] at h
  have b : ultraVal U v (ξ - ι c) ≤ ultraVal U v (ι r) := by
    unfold ι
    rw [diag,diag]
    exact Germ.coe_le.mpr ev
  rw [eq]
  apply (e (a-c) r).mpr
  rw [Valuation.comap_apply,Valuation.comap_apply,map_sub,
    show ι a - ι c = (ξ-ι c) - (ξ-ι a) by abel]
  exact (ultraVal U v).map_sub_le b ((ha c).trans b)

theorem Spherical.no_proper_immediate (sc : Spherical v)
    {E H : Type*} [Field E] [LinearOrderedCommGroupWithZero H]
    (ι : K →+* E) (w : Valuation E H) (he : v.IsEquiv (w.comap ι))
    (hi : Immediate ι w) : Function.Surjective ι := by
  intro x
  let t := w.comap ι
  have st : Spherical t := by
    intro C hn hc
    apply sc C hn
    intro B hb
    obtain ⟨a,r,rfl⟩ := hc B hb
    exact ⟨a,r,Set.ext fun _ => (he _ _).symm⟩
  let B (a : K) := {z | t (z-a) ≤ w (x-ι a)}
  have mem (a : K) : a ∈ B a := by simp [B]
  have meet (a b : K) (h : w (x-ι a) ≤ w (x-ι b)) : a ∈ B b := by
    change w (ι (a-b)) ≤ _
    rw [map_sub,show ι a - ι b = (x-ι b) - (x-ι a) by abel]
    exact w.map_sub_le le_rfl h
  obtain ⟨a,ha⟩ := st.cuts.meet B (fun i => closed_round t i _) (by
    intro a b
    rcases le_total (w (x-ι a)) (w (x-ι b)) with h|h
    · exact ⟨a,mem a,meet a b h⟩
    · exact ⟨b,meet b a h,mem b⟩)
  refine ⟨a,?_⟩
  by_contra ne
  obtain ⟨c,hc⟩ := (immediate_iff _).mp hi (x-ι a) (sub_ne_zero.mpr (Ne.symm ne))
  rw [sub_sub,←map_add] at hc
  have h : w (ι (a-(a+c))) ≤ w (x-ι (a+c)) := ha (a+c)
  rw [map_sub] at h
  exact hc.not_ge (by
    rw [show x-ι a = (x-ι (a+c)) - (ι a-ι (a+c)) by abel]
    exact w.map_sub_le le_rfl h)

theorem maximal_iff_spherical (v : Valuation K G) : MaximalField v ↔ Spherical v :=
  ⟨MaximalField.spherical,fun s _ _ _ _ => s.no_proper_immediate⟩

end ValuedImages
