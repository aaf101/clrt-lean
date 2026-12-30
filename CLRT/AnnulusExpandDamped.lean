module

public import CLRT.AnnulusExpandGaussian
public import CLRT.UpperStripMoment
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

theorem sup_norm_le_sqrt (z : Fin k → ℝ) : ‖z‖ ≤ √(colSq z) := by
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le_sqrt (Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem exp_envelope (k : ℕ) (A : ℝ) (j : ℕ) :
    Integrable (fun z : Fin k → ℝ => exp (A*(1+‖z‖)) * (1+‖z‖)^j) (gaussian 0) := by
  have hh := (Upper.central_integrable k (by norm_num : (1/2:ℝ) < 1)).const_mul
    (exp (A + (A+j)^2))
  apply hh.mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards with z
  have hz : ‖z‖^2 ≤ colSq z :=
    (pow_le_pow_left₀ (norm_nonneg _) (sup_norm_le_sqrt z) 2).trans_eq
      (sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1+‖z‖)^j ≤ exp ‖z‖ ^ j :=
    pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp ‖z‖) j
  apply (mul_le_mul_of_nonneg_left hpow (exp_pos _).le).trans
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  nlinarith only [sq_nonneg (A+j-‖z‖/2),hz]

/-- Damping the transverse exponential leaves a smooth function on
a compact set. The affine substitution costs at most one Gaussian
power per differentiation. -/
theorem gaussian_of_damped {s : Set E} {F : E → (Fin k → ℝ) → ℝ} {U K : Set G}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ F.uncurry (s ×ˢ univ))
    (L : (Fin k → ℝ) → E →ᴬ[ℝ] G) (g : G → ℝ) (A : ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hsub : K ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U)
    (hm : ∀ z, MapsTo (L z) s U)
    (hL : ∀ z, ‖(L z).contLinear‖ ≤ 1+‖z‖)
    (ht : ∀ z, ∀ p ∈ s, L z p ∈ tsupport g → L z p ∈ K)
    (he : ∀ z, ∀ p ∈ s, F p z = exp (A*(1+‖z‖)) * g (L z p)) :
    GaussianSmooth s F := by
  refine ⟨hs,hf,?_⟩
  intro j
  have hc : ContinuousOn (iteratedFDeriv ℝ j g) K := fun p hp =>
    ((hg.contDiffAt (hU.mem_nhds (hsub hp))).continuousAt_iteratedFDeriv
      (k := j) (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨_,(exp_envelope k A j).const_mul |C|,?_⟩
  intro p hp z
  have hm' := hm z hp
  have hb : ‖iteratedFDeriv ℝ j g (L z p)‖ ≤ |C| := by
    by_cases hn : L z p ∈ tsupport g
    · exact (hC _ (ht z p hp hn)).trans (le_abs_self _)
    · have hw : iteratedFDeriv ℝ j g (L z p) = 0 := by
        by_contra h
        exact hn (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := g) j (subset_closure h))
      rw [hw,norm_zero]
      exact abs_nonneg _
  have hd : ContDiffAt ℝ (j:ℕ∞ω) (g ∘ L z) p :=
    ((hg.contDiffAt (hU.mem_nhds hm')).comp p (L z).contDiff.contDiffAt).of_le (by simp)
  have he' : (fun x => F x z) =ᶠ[𝓝 p] exp (A*(1+‖z‖)) • (g ∘ L z) :=
    by filter_upwards [hs.mem_nhds hp] with x hx using he z x hx
  rw [(he'.iteratedFDeriv ℝ j).self_of_nhds,iteratedFDeriv_const_smul_apply hd,affine_jet (L z) hU hg p hm' j,
    norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (exp_pos _).le).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_left_comm |C|]
  gcongr
  exact hL z

end CLRT.Annulus

