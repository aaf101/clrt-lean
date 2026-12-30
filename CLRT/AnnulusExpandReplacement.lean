module

public import CLRT.AnnulusExpandPolynomial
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


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}


variable {z r t d α : ℝ} {b : ℕ → ℝ} {J : ℕ}

def slab (c : ℝ) := Icc (3*c/4) (3*c/2)
def core (c : ℝ) := annulus ×ˢ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/4) ×ˢ slab c

theorem core_sub (hc : 0 < c) : core c ⊆ strip c := by
  rintro p ⟨⟨hx,hx'⟩,⟨ht,ht'⟩,⟨hh,hh'⟩,h₁,h₂⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem core_lipschitz (n : ℕ) (hc : 0 < c) (a : ℝ) (hf : Supported f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ annulus, ∀ u ∈ Icc (0:ℝ) (1/2), ∀ t ∈ Icc (0:ℝ) (1/4),
      ∀ d ∈ slab c, ∀ d' ∈ slab c,
        |mix n a f (x,u,t,d)-mix n a f (x,u,t,d')| ≤ C*|d-d'| := by
  have hs := mix_smooth n hc a hf
  have hk : IsCompact (core c) := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hv : Convex ℝ (core c) := (convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_Icc _ _)))
  have hd (p : Point) (hp : p ∈ core c) : ContDiffAt ℝ ∞ (mix n a f) p :=
    hs.contDiffAt ((strip_open c).mem_nhds (core_sub hc hp))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ (mix n a f)) (core c) from fun p hp =>
      ((hd p hp).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx u hu t ht d hd₁ d' hd₂
  have hh := hv.norm_image_sub_le_of_norm_fderiv_le (fun p hp =>
    (hd p hp).differentiableAt (by simp)) hC (x := (x,u,t,d')) (y := (x,u,t,d))
    ⟨hx,hu,ht,hd₂⟩ ⟨hx,hu,ht,hd₁⟩
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs,
    max_eq_right (abs_nonneg (d-d'))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _))

theorem scale_small (hd : 0 < d) :
    ∀ᶠ B : ℝ in atTop, 1/B ∈ Icc (0:ℝ) d ∧ ∀ x ∈ annulus, 1/B/x ∈ Icc (0:ℝ) d := by
  have ht : Tendsto (fun B : ℝ => 1/B) atTop (𝓝 0) := tendsto_id.const_div_atTop 1
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds (half_pos hd))]
    with B hB hh
  refine ⟨⟨by positivity,hh.le.trans (half_lt_self hd).le⟩,?_⟩
  intro x hx
  have hp := annulus_pos hx
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by nlinarith only [hh,mul_le_mul_of_nonneg_left hx.1 hd.le])⟩

theorem sqrt_angular (ht : t ∈ angular) : √t ∈ Icc (0:ℝ) (1/4) :=
  ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by norm_num,ht.2.trans (by norm_num)⟩⟩

theorem angular_zero : (0:ℝ) ∈ angular := by constructor <;> norm_num


def calibrated (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (b : ℕ → ℝ) (J : ℕ) : Prop :=
  b 0 = zStar hα ^ 2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
    |knownCritical n α q - ∑ j ∈ Finset.range (J+1), b j * (1/q)^j| ≤ C * (1/q)^(J+1)

theorem replacement (n : ℕ) {hα : α ∈ Ioo (0:ℝ) 1} (a : ℝ)
    (hb : calibrated n hα b J) (hf : Supported f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ r ∈ annulus, ∀ w ∈ angular,
      |A n α a f B r w - contrast (model n a b J f) r (1/B) (√w)| ≤ C*(1/B^2)^(J+1) := by
  let c := zStar hα ^ 2
  have hc : 0 < c := sq_pos_of_pos (zStar_spec hα).1
  have ht : Tendsto (knownCritical n α) atTop (𝓝 c) := FirstOrder.cutoff_limit (n+1) hα
  have hs : slab c ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  have hh : ContinuousAt (poly b J) 0 := by unfold poly; fun_prop
  obtain ⟨d,hd,hq⟩ := Metric.mem_nhds_iff.mp
    (hh (show slab c ∈ 𝓝 (poly b J 0) from by rw [poly_zero,hb.1]; exact hs))
  obtain ⟨M,hM,hw⟩ := scale_estimate n b J hb.2
  obtain ⟨K,hK,hL⟩ := core_lipschitz n hc a hf
  refine ⟨2*K*M,by positivity,?_⟩
  filter_upwards [hw,annulus_eventually (ht.eventually hs),scale_small (half_pos hd),
    scale_small (show (0:ℝ)<1/2 by norm_num)] with B hw' h₁ h₂ h₃ r hr w hw''
  have hpoly : poly b J (1/B/r) ∈ slab c := by
    apply hq
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg (h₂.2 r hr).1]
    exact (h₂.2 r hr).2.trans_lt (half_lt_self hd)
  have hdiff (t : ℝ) (ht : t ∈ angular) :
      |mix n a f (point n α B r t) - model n a b J f ((r,√t),1/B)| ≤
        K * (M * (1/B^2)^(J+1)) :=
    (hL r hr _ h₃.1 _ (sqrt_angular ht) _ (h₁ r hr) _ hpoly).trans
      (mul_le_mul_of_nonneg_left (hw' r hr) hK.le)
  have hzero := hdiff 0 angular_zero
  rw [sqrt_zero] at hzero
  rw [A,contrast,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (hdiff w hw'') hzero).trans_eq (by ring))

end Expansion

end CLRT.Annulus

