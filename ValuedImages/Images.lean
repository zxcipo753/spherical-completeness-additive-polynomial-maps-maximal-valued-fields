module

public import ValuedImages.Descent

@[expose] public section
noncomputable section
namespace ValuedImages
open Filter

variable {K G I J T : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G} {p h : ℕ}

/-- A bound is represented by a field element, including zero for infinite precision. -/
def Condition (v : Valuation K G) (p h : ℕ) (B : Set (I → K)) : Prop :=
  ∃ g ∈ Affine K I p h, ∃ r : K, B = {x | v (g x) ≤ v r} ∨ B = {x | v (g x) < v r}

def Realization (v : Valuation K G) (p : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ h : ℕ, ∀ C : Set (Set (Fin n → K)),
    (∀ B ∈ C, Condition v p h B) →
    (∀ t : Finset C, ∃ x, ∀ i ∈ t, x ∈ i.val) → ∃ x, ∀ B ∈ C, x ∈ B

theorem Condition.limit {B : Set (I → K)} (hb : Condition v p h B)
    {l : Filter T} [l.NeBot] {u : T → I → K} {x : I → K}
    (hv : ∀ g ∈ Affine K I p h, ∀ᶠ t in l, v (g x) ≤ v (g (u t)))
    (hu : ∀ᶠ t in l, u t ∈ B) : x ∈ B := by
  obtain ⟨g,hg,r,e|e⟩ := hb
  · subst B
    obtain ⟨t,ht,ht'⟩ := ((hv g hg).and hu).exists
    exact ht.trans ht'
  · subst B
    obtain ⟨t,ht,ht'⟩ := ((hv g hg).and hu).exists
    exact ht.trans_lt ht'

theorem nest_finite {X : Set T} {C : Set (Set T)} (hn : Nest C) (hx : X.Nonempty)
    (hc : ∀ B ∈ C, ∃ y ∈ X, y ∈ B) (t : Finset C) :
    ∃ y ∈ X, ∀ i ∈ t, y ∈ i.val := by
  classical
  have step : t.Nonempty → ∃ a ∈ t, ∀ i ∈ t, a.val ⊆ i.val := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t _ ih =>
      intro _
      by_cases he : t.Nonempty
      · obtain ⟨b,hb,k⟩ := ih he
        rcases hn _ a.property _ b.property with e|e
        · refine ⟨a,Finset.mem_insert_self ..,?_⟩
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl|h
          · exact Set.Subset.rfl
          · exact e.trans (k _ h)
        · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl|h
          · exact e
          · exact k _ h
      · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  rcases t.eq_empty_or_nonempty with rfl|h
  · exact ⟨hx.some,hx.some_mem,by simp⟩
  obtain ⟨a,_,ha⟩ := step h
  obtain ⟨y,hy,hm⟩ := hc _ a.property
  exact ⟨y,hy,fun i hi => ha i hi hm⟩

theorem realization_iff (v : Valuation K G) (p : ℕ) [ExpChar K p] :
    Spherical v ↔ Realization v p := by
  classical
  constructor
  · intro sc n _ h C hc hfin
    choose u hu using hfin
    let U := Ultrafilter.of (atTop : Filter (Finset C))
    obtain ⟨x,hx⟩ := descend sc p h U u
    refine ⟨x,fun B hB => (hc B hB).limit hx ?_⟩
    exact ((eventually_finset_mem_atTop (⟨B,hB⟩ : C)).filter_mono
      (Ultrafilter.of_le _)).mono fun t ht => hu _ _ ht
  · intro real C hn hc
    let B (i : C) : Set (Fin 1 → K) := {x | x 0 ∈ i.val}
    have ok : ∀ A ∈ Set.range B, Condition v p 0 A := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨a,r,e⟩ := hc _ i.property
      refine ⟨_,(Affine K (Fin 1) p 0).sub_mem (affine_var 0 p 0) (affine_const a p 0),r,.inl ?_⟩
      ext x
      simp [B,e]
    have fin (t : Finset (Set.range B)) : ∃ x, ∀ i ∈ t, x ∈ i.val := by
      choose f hf using fun i : Set.range B => i.property
      obtain ⟨y,_,hy⟩ := nest_finite hn (Set.univ_nonempty (α := K)) (by
        intro A ha
        obtain ⟨a,r,rfl⟩ := hc A ha
        exact ⟨a,Set.mem_univ _,by simp⟩) (t.image f)
      refine ⟨fun _ => y,fun i hi => ?_⟩
      rw [← hf i]
      exact hy _ (Finset.mem_image_of_mem f hi)
    obtain ⟨x,hx⟩ := real 1 Nat.one_pos 0 _ ok fin
    exact ⟨x 0,fun A ha => hx _ ⟨⟨A,ha⟩,rfl⟩⟩

variable [Fintype J]

def size (v : Valuation K G) (y : J → K) : G := Finset.univ.sup fun j => v (y j)

theorem size_le {y : J → K} {r : G} : size v y ≤ r ↔ ∀ j, v (y j) ≤ r := by
  simp [size, Finset.sup_le_iff]

def ImageSpherical (v : Valuation K G) (Y : Set (J → K)) : Prop :=
  ∀ C : Set (Set (J → K)), Nest C →
    (∀ B ∈ C, ∃ a ∈ Y, ∃ r : K, B = {y ∈ Y | size v (y-a) ≤ v r}) →
    ∃ y ∈ Y, ∀ B ∈ C, y ∈ B

def Solutions (C : Set (Set (I → K))) : Set (I → K) := {x | ∀ B ∈ C, x ∈ B}

theorem image_limit [Finite I] (sc : Spherical v) (p : ℕ) [ExpChar K p] (h k : ℕ)
    (C : Set (Set (I → K))) (hc : ∀ B ∈ C, Condition v p h B)
    (P : (I → K) → J → K) (hp : ∀ j, (fun x => P x j) ∈ Affine K I p k)  (U : Ultrafilter T) (u : T → (Solutions C)) :
      ∃ x ∈ (Solutions C), ∀ a : J → K, ∀ᶠ t in (U : Filter T),
        size v (a - P x) ≤ size v (a - P (u t)) := by
    obtain ⟨x,hx'⟩ := descend sc p (max h k) U (fun t => (u t).val)
    refine ⟨x,?_,?_⟩
    · intro B hB
      exact (hc _ hB).limit (l := (U : Filter T)) (u := fun t => (u t).val)
        (fun g hg => hx' g (affine_mono (le_max_left _ _) hg))
        (Eventually.of_forall fun t => (u t).property B hB)
    · intro a
      have e := eventually_all.mpr fun j => hx' _
        (affine_mono (le_max_right _ _) ((Affine K I p k).sub_mem (affine_const (a j) p k) (hp j)))
      exact e.mono fun t ht => size_le.mpr fun j => (ht j).trans ((size_le (v := v) (y := a - P (u t))).mp le_rfl j)

theorem constrained [Finite I] (sc : Spherical v) (p : ℕ) [ExpChar K p] (h k : ℕ)
    (C : Set (Set (I → K))) (hc : ∀ B ∈ C, Condition v p h B) (hx : (Solutions C).Nonempty)
    (P : (I → K) → J → K) (hp : ∀ j, (fun x => P x j) ∈ Affine K I p k) :
    ImageSpherical v (P '' Solutions C) ∧
      ∀ b : J → K, ∃ x ∈ Solutions C, ∀ y ∈ Solutions C,
        size v (b - P x) ≤ size v (b - P y) := by
  classical
  let X := Solutions C
  constructor
  · intro D hn hd
    have fin (t : Finset D) : ∃ x : X, ∀ i ∈ t, P x ∈ i.val := by
      obtain ⟨y,⟨x,hx',rfl⟩,hy⟩ := nest_finite hn (hx.image P) (by
        intro B hB
        obtain ⟨a,ha,r,rfl⟩ := hd B hB
        exact ⟨a,ha,ha,by rw [size_le]; simp⟩) t
      exact ⟨⟨x,hx'⟩,hy⟩
    choose u hu using fin
    let U := Ultrafilter.of (atTop : Filter (Finset D))
    obtain ⟨x,hx',e⟩ := image_limit sc p h k C hc P hp U u
    have hP : P x ∈ P '' X := ⟨x,hx',rfl⟩
    refine ⟨P x,hP,fun B hB => ?_⟩
    obtain ⟨a,_,r,eq⟩ := hd B hB
    obtain ⟨t,ht,hm⟩ := ((e a).and ((eventually_finset_mem_atTop (⟨B,hB⟩ : D)).filter_mono
      (Ultrafilter.of_le _))).exists
    have he : P (u t) ∈ B := hu _ _ hm
    rw [eq] at he ⊢
    refine ⟨hP,?_⟩
    have swap (z : J → K) : size v (z-a) = size v (a-z) := by
      unfold size
      exact Finset.sup_congr rfl fun i _ => v.map_sub_swap _ _
    rw [swap]
    exact ht.trans ((swap _).symm.le.trans he.2)
  · intro b
    have fin (t : Finset X) : ∃ x : X, ∀ i ∈ t, size v (b-P x) ≤ size v (b-P i) := by
      rcases t.eq_empty_or_nonempty with rfl|ht
      · exact ⟨⟨hx.some,hx.some_mem⟩,by simp⟩
      obtain ⟨i,_,hi⟩ := t.exists_min_image (fun i => size v (b-P i.val)) ht
      exact ⟨i,hi⟩
    choose u hu using fin
    let U := Ultrafilter.of (atTop : Filter (Finset X))
    obtain ⟨x,hx',e⟩ := image_limit sc p h k C hc P hp U u
    refine ⟨x,hx',fun y hy => ?_⟩
    obtain ⟨t,ht,hm⟩ := ((e b).and ((eventually_finset_mem_atTop (⟨y,hy⟩ : X)).filter_mono
      (Ultrafilter.of_le _))).exists
    exact ht.trans (hu t _ hm)

end ValuedImages
