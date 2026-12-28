module

public import ValuedImages.Polynomials
public import ValuedImages.Elementary

@[expose] public section
noncomputable section
namespace ValuedImages
variable {K G I J : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G}

theorem cut_nests (hm : MaximalField v) {T : Type*} (a : T → K) (S : T → Set G)
    (hs : ∀ i, IsLowerSet (S i)) (hz : ∀ i, 0 ∈ S i)
    (hn : Nest (Set.range fun i => {x | v (x-a i) ∈ S i})) :
    ∃ x, ∀ i, v (x-a i) ∈ S i := by
  obtain ⟨x,hx⟩ := hm.spherical.cuts _ hn (by
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨a i,by simpa using hz i⟩,?_⟩
    intro b hb c hc x he
    have maxmem : max (v (b-a i)) (v (c-a i)) ∈ S i := by
      rcases max_choice (v (b-a i)) (v (c-a i)) with e|e
      · rw [e]; exact hb
      · rw [e]; exact hc
    apply hs i _ maxmem
    rw [←sub_add_sub_cancel x b (a i)]
    apply v.map_add_le _ (le_max_left ..)
    apply he.trans
    rw [←sub_sub_sub_cancel_right c b (a i),max_comm]
    exact v.map_sub _ _)
  exact ⟨x,fun i => hx _ ⟨i,rfl⟩⟩

theorem weighted_cut_nests [Fintype I] (hm : MaximalField v) (g : I → G)
    {T : Type*} (a : T → I → K) (S : T → Set G) (hs : ∀ i, IsLowerSet (S i))
    (hz : ∀ i, 0 ∈ S i) (hn : Nest (Set.range fun i => {x | weight v g (x-a i) ∈ S i})) :
    ∃ x, ∀ i, weight v g (x-a i) ∈ S i := by
  obtain ⟨x,hx⟩ := (hm.spherical.cuts.weighted g) _ hn (by
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨a i,by simpa [weight_zero] using hz i⟩,?_⟩
    intro b hb c hc x he
    let W := weight v g
    have maxmem : max (W (b-a i)) (W (c-a i)) ∈ S i := by
      rcases max_choice (W (b-a i)) (W (c-a i)) with e|e
      · rw [e]; exact hb
      · rw [e]; exact hc
    have swap : W (a i-b) ≤ W (b-a i) := by
      apply weight_le.mpr
      intro j
      rw [Pi.sub_apply,v.map_sub_swap]
      exact weight_bound v g (b-a i) j
    apply hs i _ maxmem
    change W (x-a i) ≤ _
    rw [←sub_sub_sub_cancel_right x (a i) b]
    refine (weight_sub v g _ _).trans (max_le (he.trans ?_) (swap.trans (le_max_left ..)))
    rw [←sub_sub_sub_cancel_right c b (a i),max_comm]
    exact weight_sub v g _ _)
  exact ⟨x,fun i => hx _ ⟨i,rfl⟩⟩

/-- Theorem 2.2. The same finite tuple and height are used throughout each family. -/
theorem simultaneous_realization (v : Valuation K G) (p : ℕ) [ExpChar K p] :
    MaximalField v ↔ Realization v p :=
  (maximal_iff_spherical v).trans (realization_iff v p)

variable [Fintype I] [Fintype J]

def polynomialMap (P : J → MvPolynomial I K) (x : I → K) (j : J) : K :=
  MvPolynomial.eval x (P j)

/-- Corollary 2.3 for arbitrary translates of polynomial maps. -/
theorem constrained_images (hm : MaximalField v) (p : ℕ) [ExpChar K p] (h : ℕ)
    (C : Set (Set (I → K))) (hc : ∀ B ∈ C, Condition v p h B)
    (hx : (Solutions C).Nonempty) (P : J → MvPolynomial I K) (hp : ∀ j, AdditivePoly (P j))
    (c : J → K) :
    ImageSpherical v ((fun x => c + polynomialMap P x) '' Solutions C) ∧
    ∀ b : J → K, ∃ x ∈ Solutions C, ∀ y ∈ Solutions C,
      size v (b - (c + polynomialMap P x)) ≤ size v (b - (c + polynomialMap P y)) := by
  choose k hk using fun j => (hp j).normal_form p
  apply constrained hm.spherical p h (Finset.univ.sup k) C hc hx
  intro j
  exact Submodule.add_mem _ (affine_const (c j) _ _)
    (affine_mono (Finset.le_sup (f := k) (Finset.mem_univ j)) (hk j))

/-- Theorem A. The valuation uses the multiplicative convention. -/
theorem theoremA (hm : MaximalField v) (P : J → MvPolynomial I K) (hp : ∀ j, AdditivePoly (P j)) :
    ImageSpherical v (Set.range (polynomialMap P)) ∧
      ∀ b : J → K, ∃ x : I → K, ∀ y : I → K,
        size v (b - polynomialMap P x) ≤ size v (b - polynomialMap P y) := by
  obtain ⟨p,hp'⟩ := ExpChar.exists K
  have eq : Solutions (∅ : Set (Set (I → K))) = Set.univ := by ext; simp [Solutions]
  have h := constrained_images hm p 0 ∅ (by simp) (by rw [eq]; exact Set.univ_nonempty) P hp 0
  simpa [eq] using h

theorem translated_scalar (hm : MaximalField v) (P : MvPolynomial I K) (hp : AdditivePoly P)
    (c : K) : ∃ x : I → K, ∀ y : I → K,
      v (MvPolynomial.eval x P + c) ≤ v (MvPolynomial.eval y P + c) := by
  obtain ⟨x,hx⟩ := (theoremA hm (fun _ : Unit => P) (fun _ => hp)).2 (fun _ => -c)
  refine ⟨x,fun y => ?_⟩
  have e (x : I → K) : -c - MvPolynomial.eval x P = -(MvPolynomial.eval x P + c) := by abel
  have h := hx y
  simp only [size,polynomialMap,Pi.sub_apply,e,v.map_neg] at h
  simpa using h

end ValuedImages
