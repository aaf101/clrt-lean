module

public import CLRT.AnnulusHullCover
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive weights and linear right inverse in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
variable {ι : Type*}

private def synthesis (D : ℝ → ι → ℝ) (S : Finset ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun p i := ∑ a ∈ S, p a * D a i
  map_add' p q := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a p := by ext; simp [mul_assoc,Finset.mul_sum]

private theorem represented (D : ℝ → ι → ℝ) (S : Finset ℝ)
    (h : (0 : ι → ℝ) ∈ interior (convexHull ℝ (D '' (S : Set ℝ))))
    (x : ι → ℝ) : ∃ p : ℝ → ℝ, (∀ a ∈ S, 0 ≤ p a) ∧ synthesis D S p = x := by
  classical
  let Q := {y : ι → ℝ | ∃ p : ℝ → ℝ, (∀ a ∈ S, 0 ≤ p a) ∧ synthesis D S p = y}
  have hQ : convexHull ℝ (D '' (S : Set ℝ)) ⊆ Q := by
    apply convexHull_min
    · rintro _ ⟨a,ha,rfl⟩
      change a ∈ S at ha
      refine ⟨Pi.single a 1,fun b _ => ?_,?_⟩
      · simp [Pi.single_apply]
        split <;> simp
      ext i
      simp [synthesis,Pi.single_apply,ha]
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ u v hu hv _
    refine ⟨u • p + v • q,fun a ha => ?_,by rw [map_add,map_smul,map_smul]⟩
    exact add_nonneg (mul_nonneg hu (hp a ha)) (mul_nonneg hv (hq a ha))
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    rw [← zero_smul ℝ x]
    exact (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      ((continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • x)).tendsto 0))
  obtain ⟨t,h₁,h₂⟩ := ((eventually_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp h))).exists
  obtain ⟨p,hp,he⟩ := hQ h₂
  have h₃ : 0 < t := h₁
  exact ⟨t⁻¹ • p,fun a ha => mul_nonneg (inv_nonneg.mpr h₃.le) (hp a ha),
    by rw [map_smul,he,inv_smul_smul₀ h₃.ne']⟩


/-- `sec:rapid`, F.1. Any interior configuration admits strictly positive
weights with the prescribed positive normalization. -/
theorem positive_weights (D : ℝ → ι → ℝ) (S : Finset ℝ) (hs : S.Nonempty)
    (h : (0 : ι → ℝ) ∈ interior (convexHull ℝ (D '' (S : Set ℝ))))
    (J : ℝ → ℝ) (hJ : ∀ a ∈ S, 0 < J a) :
    ∃ p : ℝ → ℝ, (∀ a ∈ S, 0 < p a) ∧ (∑ a ∈ S, p a * J a) = 1 ∧
      ∀ i, ∑ a ∈ S, p a * D a i = 0 := by
  obtain ⟨p,hp,he⟩ := represented D S h (-synthesis D S 1)
  let q : ℝ → ℝ := p + 1
  have hq (a : ℝ) (ha : a ∈ S) : 0 < q a := add_pos_of_nonneg_of_pos (hp a ha) one_pos
  have hz : synthesis D S q = 0 := by rw [show q = p+1 from rfl,map_add,he,neg_add_cancel]
  let A := ∑ a ∈ S, q a * J a
  have hA : 0 < A := Finset.sum_pos (fun a ha => mul_pos (hq a ha) (hJ a ha)) hs
  refine ⟨A⁻¹ • q,fun a ha => mul_pos (inv_pos.mpr hA) (hq a ha),?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact inv_mul_cancel₀ hA.ne'
  intro i
  have ht : synthesis D S (A⁻¹ • q) = 0 := by rw [map_smul,hz,smul_zero]
  exact congrFun ht i

/-- `sec:rapid`, F.2. A fixed right inverse works simultaneously at
every scale and at every order of the triangular construction. -/
theorem right_inverse (D : ℝ → ι → ℝ) (S : Finset ℝ)
    (h : (0 : ι → ℝ) ∈ interior (convexHull ℝ (D '' (S : Set ℝ)))) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ), ∀ x i, ∑ a ∈ S, L x a * D a i = x i := by
  have hr : Function.Surjective (synthesis D S) := by
    intro x
    obtain ⟨p,_,hp⟩ := represented D S h x
    exact ⟨p,hp⟩
  obtain ⟨L,hL⟩ := (synthesis D S).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hr)
  exact ⟨L,fun x i => congrFun (DFunLike.congr_fun hL x) i⟩


variable [Fintype ι] [Nonempty ι]

/-- `sec:rapid`, F.1–F.2. At the threshold take J to be the strictly
positive first coefficient left outside the cancellation system. -/
theorem select_weighted (D : ℝ → ι → ℝ)
    (h : ∀ c : ι → ℝ, c ≠ 0 → ∃ a : ℝ, 0 < a ∧ 0 < ∑ i, c i * D a i)
    (J : ℝ → ℝ) (hJ : ∀ a : ℝ, 0 < a → 0 < J a) :
    ∃ S : Finset ℝ, S.Nonempty ∧ (∀ a ∈ S, 0 < a) ∧
      (0 : ι → ℝ) ∈ interior (convexHull ℝ (D '' (S : Set ℝ))) ∧
      ∃ p : ℝ → ℝ, (∀ a ∈ S, 0 < p a) ∧ (∑ a ∈ S, p a * J a) = 1 ∧
      (∀ i, ∑ a ∈ S, p a * D a i = 0) ∧
      ∃ L : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ), ∀ x i, ∑ a ∈ S, L x a * D a i = x i := by
  obtain ⟨S,hs,hp,hi⟩ := select_finite D h
  obtain ⟨p,ht,hn,hz⟩ := positive_weights D S hs hi J (fun a ha => hJ a (hp a ha))
  exact ⟨S,hs,hp,hi,p,ht,hn,hz,right_inverse D S hi⟩

/-- `sec:rapid`, F.1–F.2. Positive probability weights and the
linear right inverse for the same finite support. -/
theorem select (D : ℝ → ι → ℝ)
    (h : ∀ c : ι → ℝ, c ≠ 0 → ∃ a : ℝ, 0 < a ∧ 0 < ∑ i, c i * D a i) :
    ∃ S : Finset ℝ, S.Nonempty ∧ (∀ a ∈ S, 0 < a) ∧
      (0 : ι → ℝ) ∈ interior (convexHull ℝ (D '' (S : Set ℝ))) ∧
      ∃ p : ℝ → ℝ, (∀ a ∈ S, 0 < p a) ∧ (∑ a ∈ S, p a) = 1 ∧
      (∀ i, ∑ a ∈ S, p a * D a i = 0) ∧
      ∃ L : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ), ∀ x i, ∑ a ∈ S, L x a * D a i = x i := by
  simpa only [mul_one] using select_weighted D h (fun _ => 1) (fun _ _ => one_pos)

end CLRT.Annulus
