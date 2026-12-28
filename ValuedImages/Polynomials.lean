module

public import ValuedImages.Images
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section
noncomputable section
namespace ValuedImages
open Polynomial
universe u
variable {K : Type u} {I J G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

/-- The identity in two disjoint blocks of indeterminates. -/
def AdditivePoly (P : MvPolynomial I K) : Prop :=
  let x : I → MvPolynomial (I ⊕ I) K := fun i : I => MvPolynomial.X (Sum.inl i)
  let y : I → MvPolynomial (I ⊕ I) K := fun i : I => MvPolynomial.X (Sum.inr i)
  MvPolynomial.aeval (x+y) P = MvPolynomial.aeval x P + MvPolynomial.aeval y P

theorem substitute {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (x : I → A) (P : MvPolynomial I K) :
    f (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun i => f (x i)) P := by
  have e : f.comp (MvPolynomial.aeval x) = MvPolynomial.aeval (fun i => f (x i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun e P

theorem AdditivePoly.add {P : MvPolynomial I K} (h : AdditivePoly P)
    {A : Type*} [CommRing A] [Algebra K A] (x y : I → A) :
    MvPolynomial.aeval (x+y) P = MvPolynomial.aeval x P + MvPolynomial.aeval y P := by
  have e := congrArg (MvPolynomial.aeval (R := K) (Sum.elim x y)) h
  simp only [map_add,substitute,Pi.add_apply,MvPolynomial.aeval_X,Sum.elim_inl,Sum.elim_inr] at e
  exact e

theorem scaled_coeff (q : K[X]) (a : K[X]) {n : ℕ} (hn : n ∈ q.support) :
    (aeval (C a * X : K[X][X]) q).coeff n = C (q.coeff n) * a ^ n := by
  rw [aeval_def,eval₂_eq_sum,coeff_sum,sum_def]
  simp only [mul_pow,algebraMap_apply,←map_pow,←mul_assoc,
    ←map_mul,coeff_C_mul_X_pow]
  simp [hn]

theorem binomial_power (p : ℕ) [ch : ExpChar K p] {n : ℕ}
    (h : (X + 1 : K[X]) ^ n = X ^ n + 1) : ∃ j ≤ n, n = p ^ j := by
  have pos : 0 < n := by
    by_contra! hn
    have hz := Nat.eq_zero_of_le_zero hn
    simp [hz] at h
  have van (i : ℕ) (hi : i ∈ Finset.Icc 1 (n-1)) : (n.choose i : K) = 0 := by
    rw [←coeff_X_add_one_pow,h,coeff_add,coeff_one,coeff_X_pow]
    rw [Finset.mem_Icc] at hi
    simp [show i ≠ n by omega, show i ≠ 0 by omega]
  cases ch with
  | zero =>
    have e : n = 1 := by
      by_contra e
      have h' := van 1 (by simp; omega)
      simp [pos.ne'] at h'
    exact ⟨0,Nat.zero_le _,by simp [e]⟩
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have e := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p) pos
      (fun i hi => Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff K p _).mp (van i hi)))
    exact ⟨_,(Nat.lt_pow_self hp.one_lt).le.trans e.ge,e⟩

theorem axis_form (p : ℕ) [ExpChar K p] (q : K[X])
    (add : ∀ x y : K[X][X], aeval (x+y) q = aeval x q + aeval y q)
    (i : I) : (fun x : I → K => aeval (x i) q) ∈ Affine K I p q.natDegree := by
  have good (n : ℕ) (hn : n ∈ q.support) : ∃ j ≤ n, n = p ^ j := by
    have e := congrArg (fun r : K[X][X] => r.coeff n) (add (C X * X) (C 1 * X))
    rw [← add_mul,←map_add,scaled_coeff q _ hn,coeff_add,scaled_coeff q _ hn,
      scaled_coeff q _ hn,←mul_add,one_pow] at e
    exact binomial_power p (mul_left_cancel₀ (show C (q.coeff n) ≠ 0 by simpa using mem_support_iff.mp hn) e)
  have eq : (fun x : I → K => aeval (x i) q) =
      ∑ n ∈ q.support, q.coeff n • (fun x : I → K => x i ^ n) := by
    ext x
    simp only [aeval_def,eval₂_eq_sum,sum_def,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [eq]
  apply Submodule.sum_mem
  intro n hn
  obtain ⟨j,hj,e⟩ := good n hn
  apply Submodule.smul_mem
  rw [e]
  exact affine_power i (hj.trans (le_natDegree_of_ne_zero (mem_support_iff.mp hn)))

theorem AdditivePoly.normal_form [Fintype I] {P : MvPolynomial I K} (h : AdditivePoly P)
    (p : ℕ) [ExpChar K p] :
    ∃ k, (fun x : I → K => MvPolynomial.eval x P) ∈ Affine K I p k := by
  classical
  let q (i : I) : K[X] := MvPolynomial.aeval (Pi.single i X : I → K[X]) P
  have axis (i : I) {A : Type u} [CommRing A] [Algebra K A] (a : A) :
      aeval a (q i) = MvPolynomial.aeval (Pi.single i a : I → A) P := by
    unfold q
    rw [substitute]
    congr 2
    funext j
    by_cases e : j = i <;> simp [e]
  have form (i : I) := axis_form p (q i) (by
    intro x y
    rw [axis,axis,axis,Pi.single_add,h.add]) i
  let f : (I → K) →+ K :=
    { toFun := fun x => MvPolynomial.aeval x P
      map_add' := h.add
      map_zero' := by simpa using (h.add (0 : I → K) 0).symm }
  have dec : (fun x : I → K => MvPolynomial.eval x P) =
      ∑ i, (fun x : I → K => aeval (x i) (q i)) := by
    ext x
    have ex : ∑ i, (Pi.single i (x i) : I → K) = x := by
      funext i; rw [Finset.sum_apply,Fintype.sum_pi_single]
    have e := map_sum f (fun i => (Pi.single i (x i) : I → K)) Finset.univ
    rw [ex] at e
    simp only [Finset.sum_apply,axis]
    simpa only [f,AddMonoidHom.coe_mk,ZeroHom.coe_mk,MvPolynomial.aeval_eq_eval] using e
  rw [dec]
  exact ⟨Finset.univ.sup fun i => (q i).natDegree, Submodule.sum_mem _ fun i hi =>
    affine_mono (Finset.le_sup (f := fun i => (q i).natDegree) hi) (form i)⟩

end ValuedImages
