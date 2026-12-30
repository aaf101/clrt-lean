module
public import CLRT.SlopeReserveCopy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration for the fixed interval in `sec:invariant` and moving interval in
`sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeWindow
open FirstOrder
open CalDerivative (density)
open SlopeReserve (cdf cdf_cont cdf_strict cdf_mono weight)
open Reserve (ydLaw)

variable {n : ℕ} {s u A B m y d a b α t L H c C z l ℓ η r : ℝ}


variable {δ E : ℝ} {p : ℝ × ℝ}

variable {w R : ℝ}


private theorem along_line (n : ℕ) (ha : 0 < a) (r : ℝ)
    (h : SlopeReserve.Calibrated n m s A) (R : ℝ)
    (hh : ∀ d ∈ SlopeReserve.strip, R ≤ Reserve.pathDerivative n a r (A-s*d) d s) :
    R * SlopeReserve.variance n s A ≤
      SlopeReserve.covariance n s A (fun d => Reserve.K n a r (A-s*d) d) := by
  let f := fun d => A-s*d
  have hf (d : ℝ) : HasDerivAt f (-s) d := by
    simpa [f] using! ((hasDerivAt_id' d).const_mul s).const_sub A
  have hd (d) (h₁ : d ∈ SlopeReserve.strip) :
      HasDerivAt (fun x => Reserve.K n a r (f x) x-R*x)
        (Reserve.pathDerivative n a r (f d) d s - R) d := by
    simpa using! (Reserve.path_derivative n ha r (one_pos.trans_le h₁.1)
      (h.pos d h₁) (hf d)).sub ((hasDerivAt_id' d).const_mul R)
  apply h.copy_bound
    (((SlopeReserve.K_cont n a r).comp
      ((show Continuous f by unfold f;fun_prop).prodMk continuous_id)).continuousOn)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun d h₁ => (hd d h₁).continuousAt.continuousWithinAt)
    (fun d h₁ => (hd d (interior_subset h₁)).differentiableAt.differentiableWithinAt)
  intro d h₁
  rw [(hd _ (interior_subset h₁)).deriv]
  exact sub_nonneg.mpr (hh _ (interior_subset h₁))

theorem base_zero (n : ℕ) (α a b L t : ℝ) (ht : 0 < t) (hl : L ≤ t)
    (hc : SlopeReserve.Calibrated n (target n α 0 t) (oldSlope n α t) (old n α t)) :
    conditional n α 0 (oldSlope n α t*t^2) L a b t = 0 := by
  rw [conditional_fixed _ _ _ _ _ ht hl,hc.eq,add_neg_cancel,zero_div]

/-- Integrating the covariance derivative in `sec:invariant`: any lower
bound on the derivative in d along the lines yields the corresponding
conditional power gain times the slope increment. -/
theorem covariance_gain (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hH : zStar hα^2 < H) :
    ∃ E k : ℝ, 0 < E ∧ 0 < k ∧ ∀ᶠ t : ℝ in atTop,
      ∀ L ≤ t, ∀ a b R : ℝ, 0 < a → 0 ≤ R →
      PathBound n a b t 0 H (zStar hα^2) E R →
      k^2 * R * (newSlope H t-oldSlope n α t) / sphereF (0:Fin (n+2)) ((b*t)^2) ≤
        conditional n α 0 H L a b t := by
  obtain ⟨E,k,hE,hk,h⟩ := uniform_path n hα hH
  refine ⟨E,k,hE,hk,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht hp L hl a b R ha hR hpath
  let I := Icc (oldSlope n α t) (newSlope H t)
  let F := fun u => exp (-(a^2)/2)*conditional n α 0 (u*t^2) L a b t
  let J := sphereF (0:Fin (n+2)) ((b*t)^2)
  let D := fun s =>
    let A := new n α 0 (s*t^2) t
    exp (-(a^2)/2) * (SlopeReserve.normalizer n s A *
      SlopeReserve.covariance n s A (fun d => Reserve.K n a (b*t) (A-s*d) d) / J)
  have hg (s) (hs : s ∈ I) : HasDerivAt F (D s) s :=
    (ht.2 s hs).2.2.2.2.2.2 L hl a b
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F D ht.1
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg s (Ioo_subset_Icc_self hs))
  have hsi : s ∈ I := Ioo_subset_Icc_self hs
  have hu := ht.2 s hsi
  let A := new n α 0 (s*t^2) t
  have hm : k^2*R ≤ SlopeReserve.normalizer n s A *
      SlopeReserve.covariance n s A (fun d => Reserve.K n a (b*t) (A-s*d) d) := by
    have hc := along_line n ha (b*t) hu.1 R (fun d hd => hpath d
      (by norm_num [band,start]; exact hd) _ (hu.2.2.1 d hd) s (by
        have hv : 0 < old n α t := cutoff_positive (n+1) hα _
        exact le_trans (by unfold oldSlope;positivity) hsi.1)
      ((le_div_iff₀ (sq_pos_of_pos hp)).mp hsi.2))
    have hr := (mul_le_mul_of_nonneg_left hu.2.2.2.2.1 hR).trans hc
    exact (le_of_eq (by ring)).trans (mul_le_mul hu.2.2.2.1 hr (mul_nonneg hR hk.le)
      hu.1.normalizer_pos.le)
  have h₀ : SlopeReserve.Calibrated n (target n α 0 t) (oldSlope n α t) (old n α t) := by
    obtain ⟨hc,hbr,_⟩ := ht.2 (oldSlope n α t) ⟨le_rfl,ht.1.le⟩
    rwa [show new n α 0 (oldSlope n α t*t^2) t = old n α t by
      linarith [hbr.1,hbr.2]] at hc
  have hj : 0 < J := sphereF_pos _ (sq_nonneg _)
  have hk' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hj.le)
    (exp_pos (-(a^2)/2)).le
  have hh := (le_div_iff₀ (sub_pos.mpr ht.1)).mp (hk'.trans_eq he)
  unfold F at hh
  rw [base_zero n α a b L t hp hl h₀, mul_zero,sub_zero,newSlope,
    div_mul_cancel₀ _ (sq_pos_of_pos hp).ne'] at hh
  apply le_of_mul_le_mul_left _ (exp_pos (-(a^2)/2))
  exact le_trans (by unfold J newSlope; ring_nf;exact le_rfl) hh

end CLRT.SlopeWindow

