module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace ValuedImages

variable {K G M I : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  [AddCommGroup M]

def Round (w : M → G) (B : Set M) : Prop :=
  B.Nonempty ∧ ∀ a ∈ B, ∀ b ∈ B, ∀ x, w (x - a) ≤ w (b - a) → x ∈ B

def Nest (C : Set (Set M)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A

def Spherical (v : Valuation K G) : Prop :=
  ∀ C : Set (Set K), Nest C →
  (∀ B ∈ C, ∃ a r : K, B = {x | v (x - a) ≤ v r}) → ∃ x, ∀ B ∈ C, x ∈ B

def CompleteCuts (w : M → G) : Prop :=
  ∀ C : Set (Set M), Nest C → (∀ B ∈ C, Round w B) → ∃ x, ∀ B ∈ C, x ∈ B

theorem round_nested {w : M → G} {A B : Set M} (ha : Round w A) (hb : Round w B)
    {c : M} (hc : c ∈ A) (hd : c ∈ B) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact .inl h
  obtain ⟨a, ha', hn⟩ := Set.not_subset.mp h
  exact .inr fun b h' => ha.2 c hc a ha' b
    (le_of_not_ge fun he => hn (hb.2 c hd b h' a he))

theorem CompleteCuts.meet {w : M → G} (hc : CompleteCuts w)
    (B : I → Set M) (hr : ∀ i, Round w (B i))
    (hm : ∀ i j, ∃ x, x ∈ B i ∧ x ∈ B j) : ∃ x, ∀ i, x ∈ B i := by
  have hn : Nest (Set.range B) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨x,h,k⟩ := hm i j
    exact round_nested (hr i) (hr j) h k
  obtain ⟨x,h⟩ := hc _ hn (by rintro _ ⟨i,rfl⟩; exact hr i)
  exact ⟨x, fun i => h _ ⟨i,rfl⟩⟩

theorem closed_round (v : Valuation K G) (c : K) (r : G) :
    Round v {x | v (x - c) ≤ r} := by
  refine ⟨⟨c, by simp⟩, ?_⟩
  intro a ha b hb x hx
  change v (x - c) ≤ r
  have h : v (b - a) ≤ r := by
    rw [← sub_sub_sub_cancel_right b a c]
    exact v.map_sub_le hb ha
  rw [← sub_add_sub_cancel x a c]
  exact v.map_add_le (hx.trans h) ha

theorem Spherical.cuts {v : Valuation K G} (sc : Spherical v) : CompleteCuts v := by
  classical
  intro C hn hr
  by_cases small : ∃ A ∈ C, ∀ B ∈ C, A ⊆ B
  · obtain ⟨A,hA,h⟩ := small
    obtain ⟨x,hx⟩ := (hr A hA).1
    exact ⟨x, fun B hB => h B hB hx⟩
  let D : Set (Set K) := {B | (∃ a r : K, B = {x | v (x-a) ≤ v r}) ∧ ∃ A ∈ C, A ⊆ B}
  have dn : Nest D := by
    rintro _ ⟨⟨a,r,rfl⟩,A,hA,h⟩ _ ⟨⟨b,s,rfl⟩,B,hB,k⟩
    rcases hn A hA B hB with t|t
    · obtain ⟨x,hx⟩ := (hr A hA).1
      exact round_nested (closed_round v a (v r)) (closed_round v b (v s)) (h hx) (k (t hx))
    · obtain ⟨x,hx⟩ := (hr B hB).1
      exact round_nested (closed_round v a (v r)) (closed_round v b (v s)) (h (t hx)) (k hx)
  obtain ⟨x,hx⟩ := sc D dn (fun _ h => h.1)
  refine ⟨x, fun B hB => ?_⟩
  have n : ¬ ∀ A ∈ C, B ⊆ A := fun t => small ⟨B,hB,t⟩
  push Not at n
  obtain ⟨A,hA,hn'⟩ := n
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp hn'
  obtain ⟨a,ha⟩ := (hr A hA).1
  have ab := (hn B hB A hA).resolve_left hn'
  refine (hr B hB).2 a (ab ha) b hb x (hx _ ⟨⟨a,b-a,rfl⟩,A,hA,?_⟩)
  exact fun y hy => le_of_not_ge fun ht => nb ((hr A hA).2 a ha y hy b ht)

variable [Fintype I]

def weight (v : Valuation K G) (g : I → G) (x : I → K) : G :=
  Finset.univ.sup fun i => v (x i) * g i

theorem weight_le {v : Valuation K G} {g : I → G} {x : I → K} {r : G} :
    weight v g x ≤ r ↔ ∀ i, v (x i) * g i ≤ r := by
  simp [weight, Finset.sup_le_iff]

theorem weight_bound (v : Valuation K G) (g : I → G) (x : I → K) (i : I) :
    v (x i) * g i ≤ weight v g x := weight_le.mp le_rfl i

theorem weight_sub (v : Valuation K G) (g : I → G) (x y : I → K) :
    weight v g (x-y) ≤ max (weight v g x) (weight v g y) := by
  apply weight_le.mpr
  intro i
  refine (mul_le_mul_of_nonneg_right (v.map_sub (x i) (y i)) zero_le).trans ?_
  rcases max_choice (v (x i)) (v (y i)) with h|h
  · rw [h]; exact le_max_of_le_left (weight_bound v g x i)
  · rw [h]; exact le_max_of_le_right (weight_bound v g y i)

theorem weight_zero (v : Valuation K G) (g : I → G) : weight v g 0 = 0 := by
  exact le_antisymm (weight_le.mpr (by simp)) zero_le

theorem CompleteCuts.weighted {v : Valuation K G} (hc : CompleteCuts v)
    (g : I → G) : CompleteCuts (weight v g) := by
  classical
  intro C hn hr
  let B (i : I) (A : C) := (fun y : I → K => y i) '' A.val
  have h (i : I) : ∃ x, ∀ A, x ∈ B i A := by
    apply hc.meet
    · intro A
      have r := hr _ A.property
      refine ⟨r.1.image _, ?_⟩
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ x hx
      refine ⟨Function.update a i x, r.2 a ha b hb _ (weight_le.mpr ?_), by simp⟩
      intro j
      by_cases e : j = i
      · subst j
        simp only [Pi.sub_apply, Function.update_self]
        exact (mul_le_mul_of_nonneg_right hx zero_le).trans (weight_bound v g (b-a) i)
      · simp [Function.update_of_ne e]
    · intro A D
      rcases hn _ A.property _ D.property with t|t
      · obtain ⟨x,hx⟩ := (hr _ A.property).1
        exact ⟨x i,⟨x,hx,rfl⟩,⟨x,t hx,rfl⟩⟩
      · obtain ⟨x,hx⟩ := (hr _ D.property).1
        exact ⟨x i,⟨x,t hx,rfl⟩,⟨x,hx,rfl⟩⟩
  choose x hx using h
  refine ⟨x, fun A hA => ?_⟩
  obtain ⟨a,ha⟩ := (hr _ hA).1
  cases isEmpty_or_nonempty I with
  | inl hI => exact (Subsingleton.elim a x) ▸ ha
  | inr hI =>
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => v ((x-a) j) * g j)
    obtain ⟨b,hb,eq⟩ := hx i ⟨A,hA⟩
    apply (hr _ hA).2 a ha b hb
    unfold weight
    rw [e]
    change b i = x i at eq
    simp only [Pi.sub_apply, ← eq]
    exact weight_bound v g (b-a) i

end ValuedImages
