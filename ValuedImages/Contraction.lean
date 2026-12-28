module

public import ValuedImages.Extension

@[expose] public section
noncomputable section
namespace ValuedImages
variable {K G M : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  [AddCommGroup M] [Module K M] {v : Valuation K G} {w : M → G}

theorem Space.swap (s : Space v w) (x y : M) : w (x-y) = w (y-x) := by
  simpa using s.scale (-1) (y-x)

theorem Space.fixed (s : Space v w) (hc : CompleteCuts w) (T : M → M)
    (into : ∀ x, w x < 1 → w (T x) < 1)
    (strict : ∀ x y, w x < 1 → w y < 1 → x ≠ y → w (T x - T y) < w (x-y)) :
    ∃ x, w x < 1 ∧ T x = x := by
  let r (x : M) := w (T x - x)
  let B (x : M) := {y | w (y-x) ≤ r x}
  let D : Set (Set M) := {A | ∃ x, w x < 1 ∧ A = B x}
  have self (x : M) : x ∈ B x := by simp [B,(s.zero 0).mpr rfl]
  have inside (x : M) (hx : w x < 1) (u : M) (hu : u ∈ B x) : w u < 1 := by
    have h : w (u-x) < 1 := lt_of_le_of_lt hu
      (lt_of_le_of_lt (s.sub _ _) (max_lt (into _ hx) hx))
    simpa using lt_of_le_of_lt (s.add (u-x) x) (max_lt h hx)
  have tri (x u y : M) : w (y-u) ≤ max (w (y-x)) (w (u-x)) := by
    simpa using s.sub (y-x) (u-x)
  have smaller (x : M) (hx : w x < 1) (u : M) (hu : u ∈ B x) : B u ⊆ B x := by
    have t : w (T u - T x) ≤ r x := by
      by_cases e : u = x
      · simp [e,(s.zero 0).mpr rfl]
      exact (strict u x (inside _ hx _ hu) hx e).le.trans hu
    have k : w (T u - x) ≤ r x := (tri (T x) x (T u)).trans
      (max_le t (by rw [s.swap]))
    have l : r u ≤ r x := (tri x u (T u)).trans (max_le k hu)
    intro y hy
    exact (tri u x y).trans (max_le (le_trans hy l) (by rw [s.swap]; exact hu))
  have step : ∀ C ⊆ D, IsChain (· ⊆ ·) C → C.Nonempty → ∃ A ∈ D, ∀ U ∈ C, A ⊆ U := by
    intro C sub chain ne
    have hn : Nest C := fun _ ha _ hb => chain.total ha hb
    obtain ⟨u,hu⟩ := hc C hn (by
      intro A ha
      obtain ⟨x,_,rfl⟩ := sub ha
      refine ⟨⟨x,self x⟩, ?_⟩
      intro a ha b hb y hy
      exact (tri a x y).trans
        (max_le (hy.trans ((tri x a b).trans (max_le hb ha))) (by rw [s.swap]; exact ha)))
    obtain ⟨A,hA⟩ := ne
    obtain ⟨x,hx,rfl⟩ := sub hA
    refine ⟨B u,⟨u,inside _ hx _ (hu _ hA),rfl⟩,?_⟩
    intro U hU
    obtain ⟨y,hy,rfl⟩ := sub hU
    exact smaller y hy u (hu _ hU)
  obtain ⟨A,_,hA⟩ := zorn_superset_nonempty D step (B 0)
    ⟨0,by rw [(s.zero 0).mpr rfl]; exact zero_lt_one,rfl⟩
  obtain ⟨x,hx,e⟩ := hA.1
  subst A
  refine ⟨x,hx,?_⟩
  by_contra h
  have inc := hA.2 (show B (T x) ∈ D from ⟨_,into x hx,rfl⟩) (smaller x hx (T x) le_rfl)
  have k : w (x - T x) ≤ r (T x) := inc (self x)
  rw [s.swap] at k
  exact (strict (T x) x (into x hx) hx h).not_ge k

end ValuedImages
