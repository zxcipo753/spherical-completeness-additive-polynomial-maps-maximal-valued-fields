module

public import ValuedImages.Transfer

@[expose] public section
noncomputable section
namespace ValuedImages
open Filter Submodule

variable {K L G α : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero G]
  {v : Valuation K G} {w : Valuation L G} {I : Type} [Fintype I]
  {l : Filter α} {σ : α → L → K} (s : Samples v w l σ)

open scoped Classical in
def leading (v : Valuation K G) (w : Valuation L G) (f : L → K) (x : L) : K :=
  if w x ∈ Set.range v then f x else 0

include s
theorem Samples.lead_bound (x : L) : ∀ᶠ t in l, v (leading v w (σ t) x) ≤ w x := by
  classical
  by_cases h : w x ∈ Set.range v
  · filter_upwards [s.equal h rfl] with t e
    simp [leading,h,e]
  · exact Eventually.of_forall fun t => by simp [leading,h]

theorem Samples.lead_term (a : K) (x : L) {r : G} (hr : r ∈ Set.range v)
    (h : v a * w x ≤ r) :
    ∀ᶠ t in l, v (a * leading v w (σ t) x - σ t (a • x)) < r ∨ r = 0 := by
  classical
  by_cases e : w x ∈ Set.range v
  · filter_upwards [s.smul a x] with t he
    simp [leading,e,he]
    exact (lt_or_eq_of_le (show 0 ≤ r from zero_le)).imp_right Eq.symm
  have ha : w (a • x) < r ∨ r = 0 := by
    rw [s.space.scale]
    rcases h.lt_or_eq with k|k
    · exact .inl k
    by_cases z : v a = 0
    · exact .inr (by rw [←k,z,zero_mul])
    obtain ⟨c,hc⟩ := hr
    exact (e ⟨c/a,by rw [v.map_div,hc,←k,mul_div_cancel_left₀ _ z]⟩).elim
  rcases ha with ht|ht
  · filter_upwards [s.below hr ht] with t he
    simp [leading,e,he]
  · exact Eventually.of_forall fun _ => .inr ht

theorem Samples.residue {b : I → L} (sb : Sep v (⇑w) b) {z : L}
    (hz : z ∈ span K (Set.range b)) (hn : z ≠ 0) (hr : w z ∈ Set.range v) :
    ∀ᶠ t in l, ∀ f : L →ₗ[K] K, (∀ i, f (b i) = leading v w (σ t) (b i)) →
      v (f z - σ t z) < w z := by
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hz
  have h := eventually_all.mpr fun i => s.lead_term (a i) (b i) hr (sb.2 a i)
  filter_upwards [h,s.sum (fun i => a i • b i)] with t ht he
  intro f hf
  rw [map_sum,he,← Finset.sum_sub_distrib]
  have h0 := w.ne_zero_iff.mpr hn
  apply v.map_sum_lt h0
  intro i _
  rw [map_smul,smul_eq_mul,hf]
  exact (ht i).resolve_right h0

variable [l.NeBot]
theorem Samples.power_value (p : ℕ) (hp : p ≠ 0) {x : L} (h : w (x^p) ∈ Set.range v) :
    w x ∈ Set.range v := by
  obtain ⟨t,h₁,h₂⟩ := ((s.equal h rfl).and (s.pow x p)).exists
  rw [h₂,map_pow,map_pow] at h₁
  exact ⟨σ t x,le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le hp).mp h₁.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le hp).mp h₁.ge)⟩

theorem Samples.initial (hc : CompleteCuts v) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (V : Submodule K L) [Module.Finite K V] (h1 : (1 : L) ∈ V)
    (b : I → L) (hn : ∀ i, b i ≠ 0) (hb : ∀ i, b i ∈ V) (hf : ∀ i, b i ^ p ∈ V) :
    ∃ f : L →ₗ[K] K, f 1 = 1 ∧ (∀ z ∈ V, v (f z) ≤ w z) ∧
      ∀ i, v ((f (b i))^p - f (b i ^ p)) < w (b i ^ p) := by
  classical
  have one : Sep v (⇑w) (fun _ : Unit => (1 : L)) := by
    refine ⟨fun _ => one_ne_zero,fun a i => ?_⟩
    cases i
    simp [s.space.scale]
  obtain ⟨J,_,d,sd,inc,hd⟩ := one.extend s.space hc V (fun _ => h1)
  have good (i : I) : ∀ᶠ t in l, ∀ f : L →ₗ[K] K,
      (∀ j, f (d j) = leading v w (σ t) (d j)) → (∀ z ∈ V, v (f z) ≤ w z) →
      v ((f (b i))^p - f (b i ^ p)) < w (b i ^ p) := by
    by_cases h : w (b i ^ p) ∈ Set.range v
    · have h' := s.power_value p hp.out.ne_zero h
      filter_upwards [s.residue sd (hd.symm ▸ hb i) (hn i) h',
        s.residue sd (hd.symm ▸ hf i) (pow_ne_zero _ (hn i)) h,s.pow (b i) p] with t ht hu he
      intro f hfd _
      rw [←sub_sub_sub_cancel_right _ _ (σ t (b i ^ p))]
      apply v.map_sub_lt
      · rw [he,←sub_pow_char,map_pow,map_pow]
        exact pow_lt_pow_left₀ (ht f hfd) zero_le hp.out.ne_zero
      · exact hu f hfd
    · refine Eventually.of_forall fun t f _ hv => ?_
      have hh : v (f (b i)^p) ≤ w (b i ^ p) := by
        rw [map_pow,map_pow]; exact pow_le_pow_left₀ zero_le (hv _ (hb i)) _
      exact lt_of_le_of_ne (v.map_sub_le hh (hv _ (hf i))) (fun e => h ⟨_,e⟩)
  obtain ⟨t,hg,hb',hfix⟩ := ((eventually_all.mpr good).and
    ((eventually_all.mpr fun j => s.lead_bound (d j)).and (s.fix 1))).exists
  obtain ⟨f,hfd⟩ := sd.assign s.space (fun j => leading v w (σ t) (d j))
  have hv : ∀ z ∈ V, v (f z) ≤ w z := by
    intro z hz
    simpa using sd.bound f (r := 1) (by simpa only [hfd,one_mul] using hb') (hd.symm ▸ hz)
  refine ⟨f,?_,hv,fun i => hg i f hfd hv⟩
  obtain ⟨j,hj⟩ := inc (Set.mem_range_self ())
  change d j = 1 at hj
  have h : w 1 ∈ Set.range v := ⟨1,by simp⟩
  rw [←hj,hfd,hj,leading,ite_eq_left h]
  simpa using hfix

end ValuedImages
