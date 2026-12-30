module
public import CLRT.SlopeReserveDefs
import all CLRT.CalDerivativeDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration on the entire residual interval in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeReserve
open FirstOrder
open CalDerivative (density)
open Reserve (K)

variable {n : ℕ} {s u A B m y d a b α t L H c C z : ℝ}


theorem density_cont {y : ℝ} (hy : 0 < y) : ContinuousAt (density 0) y :=
  CalDerivative.density_cont 0 hy

theorem Calibrated.range (h : Calibrated n m s A) :
    ∃ l r : ℝ, 0 < l ∧ ∀ d ∈ strip, A-s*d ∈ Ioo l r := by
  have hc : ContinuousOn (fun d => A-s*d) strip := by fun_prop
  have hn : strip.Nonempty := ⟨1,le_rfl,by norm_num⟩
  obtain ⟨a,ha,h₁⟩ := compact_strip.exists_isMinOn hn hc
  obtain ⟨b,_,h₂⟩ := compact_strip.exists_isMaxOn hn hc
  exact ⟨(A-s*a)/2,A-s*b+1,half_pos (h.pos a ha),fun d hd =>
    ⟨(half_lt_self (h.pos a ha)).trans_le (h₁ hd),
      (h₂ hd).trans_lt (lt_add_one _)⟩⟩

theorem path_range {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D s)
    (h : Calibrated n m s (f s)) :
    ∃ l r : ℝ, 0 < l ∧ ∀ᶠ u in 𝓝 s, ∀ d ∈ strip, f u-u*d ∈ Icc l r := by
  obtain ⟨l,r,hl,hh⟩ := h.range
  have ht : Tendsto (fun u => |f u-f s| + 2*|u-s|) (𝓝 s) (𝓝 0) := by
    simpa using! ((hf.continuousAt.sub continuousAt_const).abs.add
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).abs) :
      ContinuousAt (fun u => |f u-f s| + 2*|u-s|) s).tendsto
  refine ⟨l/2,r+l,half_pos hl,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hl))] with u hu d hd
  have hx : |(f u-u*d)-(f s-s*d)| ≤ |f u-f s| + 2*|u-s| := by
    rw [show f u-u*d-(f s-s*d) = f u-f s-d*(u-s) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ d from zero_le_one.trans hd.1)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)) _
  have h₁ := abs_lt.mp (hx.trans_lt hu)
  exact ⟨by linarith [(hh d hd).1],by linarith [(hh d hd).2]⟩

theorem path_derivative {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D s)
    (h : Calibrated n m s (f s)) (G Z : ℝ → ℝ → ℝ)
    (hg : ∀ u : ℝ, IntegrableOn (fun d => G d (f u - u*d)) strip (chiSqLaw (n+1)))
    (hz : ∀ l r : ℝ, 0 < l → ContinuousOn (Function.uncurry Z) (strip ×ˢ Icc l r))
    (hd : ∀ d ∈ strip, ∀ y, 0 < y → HasDerivAt (G d) (Z d y) y) :
    HasDerivAt (fun u => ∫ d in strip, G d (f u-u*d) ∂chiSqLaw (n+1))
      (∫ d in strip, Z d (f s-s*d)*(D-d) ∂chiSqLaw (n+1)) s := by
  obtain ⟨l,r,hl,he⟩ := path_range hf h
  obtain ⟨M,hM⟩ := (compact_strip.prod isCompact_Icc).exists_bound_of_continuousOn (hz l r hl)
  let F := fun u d => (G d (f u-u*d)-G d (f s-s*d))/(u-s)
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : slope (fun u => ∫ d in strip, G d (f u-u*d) ∂chiSqLaw (n+1)) s =
      fun u => ∫ d in strip, F u d ∂chiSqLaw (n+1) := by
    ext u
    rw [slope_def_field,← integral_sub (hg u) (hg s),←integral_div]
  rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => |M| * (|D|+1+2))
  · exact Eventually.of_forall fun u => (((hg u).sub (hg s)).div_const (u-s)).aestronglyMeasurable
  · have hh := ((hasDerivAt_iff_tendsto_slope.mp hf).abs).eventually
      (gt_mem_nhds (lt_add_one |D|))
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hh,self_mem_nhdsWithin] with u hu hf' hne
    filter_upwards [ae_restrict_mem meas_strip] with d hdd
    have hv : u ≠ s := hne
    have hm := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y (hy : y ∈ Icc l r) => (hd d hdd y (hl.trans_le hy.1)).hasDerivWithinAt)
      (fun y hy => (hM (d,y) ⟨hdd,hy⟩).trans (le_abs_self M))
      (he.self_of_nhds d hdd) (hu d hdd)
    have ha : |(f u - f s)/(u-s)| ≤ |D|+1 := by
      simpa only [slope_def_field] using le_of_lt hf'
    have hb : |((f u-u*d)-(f s-s*d))/(u-s)| ≤ |D|+1+2 := by
      rw [show (f u-u*d)-(f s-s*d) = f u-f s-d*(u-s) by ring,sub_div,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr hv)]
      exact (abs_sub _ _).trans (add_le_add ha ((abs_of_nonneg
        (show 0≤d from zero_le_one.trans hdd.1)).le.trans hdd.2))
    rw [abs_div] at hb
    rw [show F u d = _ from rfl,norm_div,Real.norm_eq_abs (u-s)]
    exact (div_le_div_of_nonneg_right hm (abs_nonneg _)).trans (by
      rw [mul_div_assoc,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  · exact integrable_const _
  filter_upwards [ae_restrict_mem meas_strip] with d hdd
  have hd' : HasDerivAt (fun x => f x-x*d) (D-d) s := by
    simpa using! hf.sub ((hasDerivAt_id' s).mul_const d)
  apply (hasDerivAt_iff_tendsto_slope.mp ((hd d hdd _ (h.pos d hdd)).comp s hd')).congr'
  exact Eventually.of_forall fun u => slope_def_field _ _ _

def weight (s A d : ℝ) := density 0 (A-s*d)

def normalizer (n : ℕ) (s A : ℝ) := ∫ d in strip, weight s A d ∂chiSqLaw (n+1)

def mean (n : ℕ) (s A : ℝ) :=
  (∫ d in strip, weight s A d*d ∂chiSqLaw (n+1))/normalizer n s A

theorem Calibrated.cont (h : Calibrated n m s A) : ContinuousOn (weight s A) strip :=
  fun d hd => ((density_cont (h.pos d hd)).comp (f := fun x => A-s*x)
    (show ContinuousAt (fun x => A-s*x) d by fun_prop)).continuousWithinAt

theorem Calibrated.integrable (h : Calibrated n m s A) :
    IntegrableOn (weight s A) strip (chiSqLaw (n+1)) :=
  h.cont.integrableOn_compact compact_strip

theorem Calibrated.normalizer_pos (h : Calibrated n m s A) : 0 < normalizer n s A := by
  obtain ⟨d,hd,hh⟩ := compact_strip.exists_isMinOn
    (show strip.Nonempty from ⟨1,le_rfl,by norm_num⟩) h.cont
  have ht := setIntegral_mono_on (integrable_const (weight s A d)) h.integrable
    meas_strip (fun _ hu => hh hu)
  rw [setIntegral_const,smul_eq_mul] at ht
  exact (mul_pos (strip_pos n) (CalDerivative.density_pos _ (h.pos d hd))).trans_le ht

theorem Calibrated.trial (h : Calibrated n m s A) (D : ℝ) :
    HasDerivAt (fun u => mass n u (A + (u-s)*D))
      (normalizer n s A * (D - mean n s A)) s := by
  let f := fun u => A+(u-s)*D
  have hf : HasDerivAt f D s := by
    simpa [f] using! (((hasDerivAt_id' s).sub_const s).mul_const D).const_add A
  have he : f s = A := by simp [f]
  have hc : Calibrated n m s (f s) := by rw [he]; exact h
  have ht := path_derivative hf hc (fun _ => cdf) (fun _ => density 0)
    (fun u => mass_int n u (f u)) (fun _ _ hl p hp =>
      ((density_cont (hl.trans_le hp.2.1)).comp continuousAt_snd).continuousWithinAt)
    (fun _ _ _ hy => CalDerivative.cdf_deriv 0 hy)
  rw [he] at ht
  have hi : IntegrableOn (fun d => weight s A d * d) strip (chiSqLaw (n+1)) :=
    (h.cont.mul continuousOn_id).integrableOn_compact compact_strip
  simp_rw [mul_sub] at ht
  have hi₀ := h.integrable
  unfold weight at hi hi₀
  rw [integral_sub (hi₀.mul_const D) hi,integral_mul_const] at ht
  rw [mean,mul_sub,mul_div_cancel₀ _ h.normalizer_pos.ne']
  exact ht

/-- Appendix `sec:invariant`. The slope derivative of the intercept is the
mean residual under the density on the moving conditional boundary. -/
theorem Calibrated.deriv (h : Calibrated n m s A) :
    HasDerivAt (intercept n m) (mean n s A) s := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_order.mpr
  constructor
  · intro D hD
    have hd := (hasDerivAt_iff_tendsto_slope.mp (h.trial D)).eventually
      (gt_mem_nhds (mul_neg_of_pos_of_neg h.normalizer_pos (sub_neg.mpr hD)))
    filter_upwards [hd,h.eventually.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with u hu h₁ h₂
    have hh : (mass n u (A+(u-s)*D)-m)/(u-s) < 0 := by
      simpa only [slope_def_field,sub_self,zero_mul,add_zero,h.equal,mem_Iio] using hu
    rw [slope_def_field,h.eq]
    have ha : u ≠ s := h₂
    rcases lt_or_gt_of_ne ha with hl|hl
    · rw [lt_div_iff_of_neg (sub_neg.mpr hl)]
      rw [div_lt_iff_of_neg (sub_neg.mpr hl),zero_mul] at hh
      by_contra! hn
      have hi : mass n u (A+(u-s)*D) ≤ m := (mass_mono n
        (fun d _ => sub_le_sub_right (by nlinarith only [hn]) _)).trans h₁.1.equal.le
      linarith
    rw [lt_div_iff₀ (sub_pos.mpr hl)]
    rw [div_lt_iff₀ (sub_pos.mpr hl),zero_mul] at hh
    by_contra! hn
    have hi : m ≤ mass n u (A+(u-s)*D) := h₁.1.equal.ge.trans
      (mass_mono n (fun d _ => sub_le_sub_right (by nlinarith only [hn]) _))
    linarith
  intro D hD
  have hd := (hasDerivAt_iff_tendsto_slope.mp (h.trial D)).eventually
    (lt_mem_nhds (mul_pos h.normalizer_pos (sub_pos.mpr hD)))
  filter_upwards [hd,h.eventually.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with u hu h₁ h₂
  have hh : 0 < (mass n u (A+(u-s)*D)-m)/(u-s) := by
    simpa only [slope_def_field,sub_self,zero_mul,add_zero,h.equal,mem_Ioi] using hu
  rw [slope_def_field,h.eq]
  have ha : u ≠ s := h₂
  rcases lt_or_gt_of_ne ha with hl|hl
  · rw [div_lt_iff_of_neg (sub_neg.mpr hl)]
    rw [lt_div_iff_of_neg (sub_neg.mpr hl),zero_mul] at hh
    by_contra! hn
    have hi : m ≤ mass n u (A+(u-s)*D) := h₁.1.equal.ge.trans
      (mass_mono n (fun d _ => sub_le_sub_right (by nlinarith only [hn]) _))
    linarith
  rw [div_lt_iff₀ (sub_pos.mpr hl)]
  rw [lt_div_iff₀ (sub_pos.mpr hl),zero_mul] at hh
  by_contra! hn
  have hi : mass n u (A+(u-s)*D) ≤ m := (mass_mono n
    (fun d _ => sub_le_sub_right (by nlinarith only [hn]) _)).trans h₁.1.equal.le
  linarith

end CLRT.SlopeReserve

