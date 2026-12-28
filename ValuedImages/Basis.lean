module

public import ValuedImages.Balls

@[expose] public section
noncomputable section
namespace ValuedImages
open Submodule
variable {K G M : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  [AddCommGroup M] [Module K M] {v : Valuation K G} {w : M → G}
  {I : Type} [Fintype I] {b : I → M}

structure Space (v : Valuation K G) (w : M → G) : Prop where
  zero : ∀ x, w x = 0 ↔ x = 0
  sub : ∀ x y, w (x-y) ≤ max (w x) (w y)
  scale : ∀ (a : K) x, w (a • x) = v a * w x

def Sep (v : Valuation K G) (w : M → G) (b : I → M) : Prop :=
  (∀ i, b i ≠ 0) ∧ ∀ (a : I → K) i, v (a i) * w (b i) ≤ w (∑ j, a j • b j)

theorem Space.add (s : Space v w) (x y : M) : w (x+y) ≤ max (w x) (w y) := by
  have e : w (-y) = w y := by simpa using s.scale (-1) y
  simpa [e] using s.sub x (-y)

theorem Space.sum (s : Space v w) (f : I → M) {r : G} (h : ∀ i, w (f i) ≤ r) :
    w (∑ i, f i) ≤ r := by
  classical
  suffices ∀ t : Finset I, w (∑ i ∈ t, f i) ≤ r from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [(s.zero 0).mpr rfl]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (s.add _ _).trans (max_le (h i) ih)

theorem Sep.independent (sb : Sep v w b) (s : Space v w) : LinearIndependent K b := by
  apply Fintype.linearIndependent_iff.mpr
  intro a e i
  have h := sb.2 a i
  rw [e, (s.zero 0).mpr rfl] at h
  exact v.zero_iff.mp ((mul_eq_zero.mp (le_antisymm h zero_le)).resolve_right
    (mt (s.zero _).mp (sb.1 i)))

theorem Sep.assign (sb : Sep v w b) (s : Space v w) (y : I → K) :
    ∃ f : M →ₗ[K] K, ∀ i, f (b i) = y i := by
  let l := sb.independent s
  obtain ⟨f,hf⟩ := ((Finsupp.linearCombination K y).comp l.repr).exists_extend
  refine ⟨f, fun i => ?_⟩
  let x : span K (Set.range b) := ⟨b i, subset_span (Set.mem_range_self i)⟩
  have e := LinearMap.congr_fun hf x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, l.repr_eq_single i x rfl,
      Finsupp.linearCombination_single, one_smul] at e
  exact e

theorem Sep.bound (sb : Sep v w b) (f : M →ₗ[K] K) {r : G}
    (h : ∀ i, v (f (b i)) ≤ r * w (b i)) {z : M} (hz : z ∈ span K (Set.range b)) :
    v (f z) ≤ r * w z := by
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hz
  rw [map_sum]
  apply v.map_sum_le
  intro i _
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_mul_of_nonneg_left (h i) zero_le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (sb.2 a i) zero_le)

theorem Sep.best (sb : Sep v w b) (s : Space v w) (hc : CompleteCuts v) (z : M) :
    ∃ u ∈ span K (Set.range b), ∀ t ∈ span K (Set.range b), w (z-u) ≤ w (z-t) := by
  let f (a : I → K) := ∑ i, a i • b i
  let g (i : I) := w (b i)
  have dist (a d : I → K) : weight v g (a-d) = w (f a - f d) := by
    have e : f a - f d = f (a-d) := by simp [f, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [e]
    refine le_antisymm (weight_le.mpr (sb.2 _)) (s.sum _ fun i => ?_)
    rw [s.scale]
    exact weight_bound v g (a-d) i
  let B (a : I → K) := {d | weight v g (d-a) ≤ w (z-f a)}
  have self (a : I → K) : a ∈ B a := by simp [B, weight_zero]
  have round (a : I → K) : Round (weight v g) (B a) := by
    refine ⟨⟨a,self a⟩, ?_⟩
    intro c hc' d hd x hx
    change weight v g (x-a) ≤ _
    have h : weight v g (d-c) ≤ w (z-f a) := by
      rw [← sub_sub_sub_cancel_right d c a]
      exact (weight_sub _ _ _ _).trans (max_le hd hc')
    rw [← sub_sub_sub_cancel_right x a c]
    have ha : weight v g (a-c) ≤ w (z-f a) := by
      apply weight_le.mpr
      intro i
      rw [Pi.sub_apply, v.map_sub_swap]
      exact weight_le.mp hc' i
    exact (weight_sub _ _ _ _).trans (max_le (hx.trans h) ha)
  have meet (a d : I → K) (h : w (z-f d) ≤ w (z-f a)) : d ∈ B a := by
    change weight v g (d-a) ≤ _
    rw [dist, show f d - f a = (z-f a) - (z-f d) by abel]
    exact (s.sub _ _).trans (max_le le_rfl h)
  obtain ⟨a,ha⟩ := (hc.weighted g).meet B round (by
    intro c d
    rcases le_total (w (z-f d)) (w (z-f c)) with h|h
    · exact ⟨d,meet c d h,self d⟩
    · exact ⟨c,self c,meet d c h⟩)
  refine ⟨f a,(mem_span_range_iff_exists_fun K).mpr ⟨a,rfl⟩, ?_⟩
  intro t ht
  obtain ⟨d,rfl⟩ := (mem_span_range_iff_exists_fun K).mp ht
  have he : weight v g (a-d) ≤ w (z-f d) := ha d
  rw [dist] at he
  rw [show z-f a = (z-f d) - (f a-f d) by abel]
  exact (s.sub _ _).trans (max_le le_rfl he)

theorem Sep.adjoin (sb : Sep v w b) (s : Space v w) (hc : CompleteCuts v)
    {z : M} (hz : z ∉ span K (Set.range b)) :
    ∃ u ∈ span K (Set.range b), Sep v w (fun i : Option I => i.elim (z-u) b) := by
  let W := span K (Set.range b)
  obtain ⟨u,hu,best⟩ := sb.best s hc z
  refine ⟨u,hu,?_,?_⟩
  · rintro (_|i)
    · exact sub_ne_zero.mpr (fun e => hz (e.symm ▸ hu))
    · exact sb.1 i
  intro a
  rw [Fintype.sum_option]
  let t := ∑ i, a (some i) • b i
  have ht : t ∈ W := (mem_span_range_iff_exists_fun K).mpr ⟨_,rfl⟩
  let c := a none
  change ∀ i : Option I, v (a i) * w (i.elim (z-u) b) ≤ w (c • (z-u) + t)
  have h : w (c • (z-u)) ≤ w (c • (z-u)+t) := by
    by_cases e : c = 0
    · simp [e, (s.zero 0).mpr rfl]
    have eq : c • (z-(u-c⁻¹ • t)) = c • (z-u)+t := by
      rw [sub_sub_eq_add_sub, add_sub_right_comm, smul_add, smul_inv_smul₀ e]
    rw [← eq, s.scale, s.scale]
    exact mul_le_mul_of_nonneg_left (best _ (W.sub_mem hu (W.smul_mem _ ht))) zero_le
  rintro (_|i)
  · rw [s.scale] at h; exact h
  · apply (sb.2 (fun j => a (some j)) i).trans
    change w t ≤ _
    exact (show w t ≤ max (w (c • (z-u)+t)) (w (c • (z-u))) by
      simpa using s.sub (c • (z-u)+t) (c • (z-u))).trans (max_le le_rfl h)

theorem Sep.extend (sb : Sep v w b) (s : Space v w) (hc : CompleteCuts v)
    (V : Submodule K M) [Module.Finite K V] (hb : ∀ i, b i ∈ V) :
    ∃ (J : Type) (_ : Fintype J) (d : J → M), Sep v w d ∧
      Set.range b ⊆ Set.range d ∧ span K (Set.range d) = V := by
  classical
  obtain ⟨t,ht⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K V)
  suffices ∀ r : Finset M, (∀ z ∈ r, z ∈ V) →
      ∃ (J : Type) (_ : Fintype J) (d : J → M), Sep v w d ∧ Set.range b ⊆ Set.range d ∧
        (∀ j, d j ∈ V) ∧ ∀ z ∈ r, z ∈ span K (Set.range d) by
    have sub : ∀ z ∈ t, z ∈ V := by rw [← ht]; exact fun z hz => subset_span (show z ∈ (t : Set M) from hz)
    obtain ⟨J,f,d,sd,hd,hv,hs⟩ := this t sub
    refine ⟨J,f,d,sd,hd,le_antisymm (span_le.mpr ?_) ?_⟩
    · rintro _ ⟨j,rfl⟩; exact hv j
    · rw [←ht]; exact span_le.mpr (fun z hz => hs z hz)
  intro r
  induction r using Finset.induction_on with
  | empty => exact fun _ => ⟨_,inferInstance,b,sb,Set.Subset.rfl,hb,by simp⟩
  | @insert z r _ ih =>
    intro hv
    obtain ⟨J,f,d,sd,hd,hm,hs⟩ := ih (fun y hy => hv y (Finset.mem_insert_of_mem hy))
    by_cases e : z ∈ span K (Set.range d)
    · exact ⟨J,f,d,sd,hd,hm,by simpa using And.intro e hs⟩
    obtain ⟨u,hu,he⟩ := sd.adjoin s hc e
    let q (i : Option J) := i.elim (z-u) d
    have inc : Set.range d ⊆ Set.range q := by rintro _ ⟨j,rfl⟩; exact ⟨some j,rfl⟩
    have sub : span K (Set.range d) ≤ V := span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hm j)
    refine ⟨_,inferInstance,q,he,hd.trans inc,?_,?_⟩
    · rintro (_|j)
      · exact V.sub_mem (hv _ (Finset.mem_insert_self ..)) (sub hu)
      · exact hm j
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · simpa [q] using (span K (Set.range q)).add_mem
          (subset_span (Set.mem_range_self (f := q) none)) (span_mono inc hu)
      · exact span_mono inc (hs _ h)

end ValuedImages
