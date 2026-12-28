module

public import ValuedImages.Immediate

@[expose] public section
noncomputable section
namespace ValuedImages
open Polynomial IntermediateField

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {H G : Type*} [LinearOrderedCommGroupWithZero H] [LinearOrderedCommGroupWithZero G]
  {w : Valuation L H} {v : Valuation K G}

def Cluster (K : Type u) [Field K] [Algebra K L] (w : Valuation L H) (x y : L) : Prop :=
  ∀ a : K, w (x-y) ≤ w (x-algebraMap K L a)

theorem avoid_roots {x y : L} (hy : Cluster K w x y) (t : Multiset L)
    (ht : ∀ z ∈ t, ¬ Cluster K w x z) :
    ∃ a : K, ∀ z ∈ t, w (y-algebraMap K L a) < w (y-z) := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons z t ih =>
    obtain ⟨b,hb⟩ := ih (fun r hr => ht r (Multiset.mem_cons_of_mem hr))
    have h := ht z (Multiset.mem_cons_self ..)
    unfold Cluster at h
    push Not at h
    obtain ⟨a,ha⟩ := h
    have k : w (y-algebraMap K L a) < w (y-z) := by
      have e := (hy a).trans_lt ha
      have eq : w (y-z) = w (x-z) := by
        apply w.map_eq_of_sub_lt
        rw [sub_sub_sub_cancel_right,w.map_sub_swap]; exact e
      rw [eq,show y-algebraMap K L a = (x-algebraMap K L a)-(x-y) by abel]
      exact w.map_sub_lt ha e
    rcases le_total (w (y-algebraMap K L a)) (w (y-algebraMap K L b)) with g|g
    · refine ⟨a,fun r hr => ?_⟩
      rcases Multiset.mem_cons.mp hr with rfl|h
      · exact k
      · exact g.trans_lt (hb _ h)
    · refine ⟨b,fun r hr => ?_⟩
      rcases Multiset.mem_cons.mp hr with rfl|h
      · exact g.trans_lt k
      · exact hb _ h

variable [IsAlgClosed L]

theorem approximate_poly {x y : L} (hy : Cluster K w x y) {P : K[X]} (hn : P ≠ 0)
    (h : ∀ z, Cluster K w x z → aeval z P ≠ 0) :
    ∃ a : K, Near w (aeval y P) (algebraMap K L a) := by
  let Q := P.map (algebraMap K L)
  have nq : Q ≠ 0 := Polynomial.map_ne_zero hn
  obtain ⟨a,ha⟩ := avoid_roots hy Q.roots (by
    intro z hz he
    apply h z he
    rw [aeval_def,←eval_map]
    exact (mem_roots nq).mp hz)
  refine ⟨P.eval a,?_⟩
  rw [aeval_def,← eval_map,←eval₂_at_apply,←eval_map]
  rw [(IsAlgClosed.splits Q).eval_eq_prod_roots,(IsAlgClosed.splits Q).eval_eq_prod_roots]
  apply Near.mul _ (near_roots _ _ _ _ ha)
  unfold Near
  rw [sub_self,map_zero]
  exact w.pos_iff.mpr (leadingCoeff_ne_zero.mpr nq)

theorem cluster_choice (K : Type u) [Field K] [Algebra K L] (w : Valuation L H) (x : L) :
    ∃ y, Cluster K w x y ∧ ∀ P : K[X], aeval y P ≠ 0 →
      ∃ a : K, Near w (aeval y P) (algebraMap K L a) := by
  classical
  let bad (n : ℕ) := ∃ (Q : K[X]) (y : L), Q ≠ 0 ∧ Q.natDegree = n ∧
    Cluster K w x y ∧ aeval y Q = 0
  by_cases ex : ∃ n, bad n
  · obtain ⟨Q,y,nq,deg,hy,hq⟩ := Nat.find_spec ex
    let R := Q * C Q.leadingCoeff⁻¹
    have mr : R.Monic := monic_mul_leadingCoeff_inv nq
    have er : aeval y R = 0 := by simp [R,hq]
    have nr : R ≠ 1 := by intro e; simp [e] at er
    refine ⟨y,hy,fun P hp => ?_⟩
    have d := natDegree_modByMonic_lt P mr nr
    rw [show R.natDegree = Nat.find ex from
      (natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr nq))).trans deg] at d
    have eq := aeval_modByMonic_eq_self_of_root (p := P) er
    have nz : P %ₘ R ≠ 0 := fun e => hp (eq.symm.trans (by rw [e,map_zero]))
    rw [← eq]
    exact approximate_poly hy nz fun z hz he => d.not_ge
      (Nat.find_min' ex ⟨_,z,nz,rfl,hz,he⟩)
  · have hx : Cluster K w x x := by intro a; simp
    refine ⟨x,hx,fun P hp => approximate_poly hx (fun e => hp (by rw [e,map_zero])) ?_⟩
    exact fun z hz he => ex ⟨_,P,z,(fun e => hp (by rw [e,map_zero])),rfl,hz,he⟩

theorem cluster_base {H : Type u} [LinearOrderedCommGroupWithZero H]
    {w : Valuation L H} (hm : MaximalField v)
    (he : v.IsEquiv (w.comap (algebraMap K L))) (x : L) :
    ∃ a : K, Cluster K w x (algebraMap K L a) := by
  obtain ⟨y,hy,ap⟩ := cluster_choice K w x
  let S := K⟮y⟯
  let W := w.comap S.val.toRingHom
  have hi : Immediate (algebraMap K S) W := by
    apply (immediate_iff _).mpr
    intro z hz
    have nz : (z : L) ≠ 0 := fun h => hz (Subtype.ext h)
    obtain ⟨r,s,h⟩ := (mem_adjoin_simple_iff K (z : L)).mp z.property
    rw [h] at nz
    obtain ⟨a,ha⟩ := ap r (fun e => nz (by rw [e,zero_div]))
    obtain ⟨b,hb⟩ := ap s (fun e => nz (by rw [e,div_zero]))
    refine ⟨a/b,?_⟩
    change w ((z : L)-algebraMap K L (a/b)) < w (z : L)
    rw [map_div₀,h]
    exact ha.div hb
  obtain ⟨a,ha⟩ := hm S H (algebraMap K S) W he hi (AdjoinSimple.gen K y)
  have e : algebraMap K L a = y := congrArg (fun z : S => (z : L)) ha
  exact ⟨a,e.symm ▸ hy⟩

end ValuedImages
