module

public import CLRT.AnnulusExpandFlat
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

variable {m l j : ℕ} {K : ℝ}

theorem flat_derivative (m : ℕ) (hK : 0 < K)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ f t)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), |f t| ≤ K * t^(m+1)) :
    iteratedDeriv m f 0 = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let C := |iteratedDeriv (m+1) f 0| + 1
    have hc : ContinuousAt (iteratedDeriv (m+1) f) 0 := by
      have hd := hs.self_of_nhds.continuousAt_iteratedFDeriv (k := m+1) (by simp)
      rw [show iteratedDeriv (m+1) f = fun t => iteratedFDeriv ℝ (m+1) f t (fun _ => 1) by
        ext;exact iteratedDeriv_eq_iteratedFDeriv]
      exact hd.eval continuousAt_const
    have hc' : ∀ᶠ t in 𝓝 (0:ℝ), |iteratedDeriv (m+1) f t| < C :=
      hc.abs.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hs.and hc')
    have hz (i : ℕ) (hi : i < m) : iteratedDeriv i f 0 = 0 := by
      apply ih i hi
      filter_upwards [hb,Ioc_mem_nhdsGT zero_lt_one] with t ht ht'
      exact ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht'.1.le ht'.2 (Nat.succ_le_succ hi.le)) hK.le)
    let D := K + C/(m+1).factorial
    have hd : Tendsto (fun t : ℝ => D*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt
        (s := Ioi 0) |>.tendsto.const_mul D
    have hh : |iteratedDeriv m f 0 / (m.factorial:ℝ)| ≤ 0 := by
      apply ge_of_tendsto hd
      filter_upwards [hb,Ioo_mem_nhdsGT hδ] with t ht h₁
      have hw {w : ℝ} (hw : w ∈ Icc 0 t) : w ∈ ball (0:ℝ) δ := by
        rw [mem_ball,dist_zero_right,Real.norm_of_nonneg hw.1]
        exact hw.2.trans_lt h₁.2
      have hm := taylor_bound m h₁.1.le (fun _ hx => (h (hw hx)).1)
        (fun _ hx => (h (hw hx)).2.le)
      rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi => by
        rw [hz i (Finset.mem_range.mp hi),zero_div,mul_zero]),zero_add] at hm
      have hp := h₁.1
      apply le_of_mul_le_mul_left _ (show 0 < t^m by positivity)
      rw [← abs_of_pos (show 0 < t^m by positivity),← abs_mul]
      refine (abs_le.mpr ?_)
      have h₀ : |t^m * (iteratedDeriv m f 0 / (m.factorial:ℝ))| ≤
          K * t^(m+1) + C/(m+1).factorial * t^(m+1) := by
        simpa only [sub_sub_cancel] using (abs_sub _ _).trans (add_le_add ht hm)
      have he : |t^m| * (D*t) = K * t^(m+1) + C/(m+1).factorial * t^(m+1) := by
        rw [abs_of_pos (by positivity : 0 < t^m)]
        unfold D
        ring
      rw [he]
      exact abs_le.mp h₀
    simpa [Nat.factorial_ne_zero] using hh


theorem mixed_zero (n : ℕ) (a : ℝ) (J j l : ℕ) (hc : 0 < c) (hb : b 0 = c)
    (hf : Supported f) (hr : r ∈ annulus)
    (hK : 0 < K) (h : ∀ y : ℝ, |f y| ≤ K * |y-r|^(2*l+1)) :
    mixed (model n a b J f) l j r = 0 := by
  have hw := model_smooth n a b J hc hf
  have h0 : (r,(0:ℝ)) ∈ openBox := box_sub_open ⟨hr,by constructor <;> norm_num⟩
  obtain ⟨L,hL,hl⟩ := mix_growth n hc a hf hK h
  have hz : (fun t => evenPart (model n a b J f) l (r,t)) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [(show ContinuousAt (fun t => (r,t)) (0:ℝ) by fun_prop)
      (box_open.mem_nhds h0)] with t ht
    have hp : ∀ᶠ u in 𝓝 (0:ℝ), ((r,t),u) ∈ window b J c :=
      (show ContinuousAt (fun u => ((r,t),u)) (0:ℝ) by fun_prop)
        ((window_open b J c).mem_nhds (window_center hc hb J _ ht))
    have hs : ∀ᶠ u in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (fun y => model n a b J f ((r,t),y)) u := by
      filter_upwards [hp] with u hu
      exact (hw.contDiffAt ((window_open b J c).mem_nhds hu)).comp u
        (show ContDiffAt ℝ ∞ (fun y => ((r,t),y)) u by fun_prop)
    have hg : ∀ᶠ u in 𝓝[>] (0:ℝ), |model n a b J f ((r,t),u)| ≤ L * u^(2*l+1) := by
      filter_upwards [hp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hu'
      have hh := hl _ hu.2 rfl
      change |model n a b J f ((r,t),u)| ≤ L * |u|^(2*l+1) at hh
      rwa [abs_of_pos (show 0 < u from hu')] at hh
    rw [evenPart,evenCoeff,flat_derivative (2*l) hL hs hg,zero_div]
  change iteratedDeriv (2*j) (fun t => evenPart (model n a b J f) l (r,t)) 0 / _ = _
  rw [hz.iteratedDeriv_eq,iteratedDeriv_const]
  simp


theorem mixed_support (n : ℕ) (a : ℝ) (J j l : ℕ) (hc : 0 < c) (hb : b 0 = c)
    (hf : RegularBump f) (hr : r ∈ annulus) (hr' : r ∉ Icc (1:ℝ) 2) :
    mixed (model n a b J f) l j r = 0 := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (isClosed_Icc.isOpen_compl.mem_nhds hr')
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hf.smooth.continuous.continuousOn
  refine mixed_zero n a J j l hc hb (regular_supported hf) hr
    (show 0 < (|C|+1)/δ^(2*l+1) by positivity) ?_
  intro y
  by_cases hy : f y = 0
  · rw [hy,abs_zero]; positivity
  have hm := hf.support hy
  have hd : δ ≤ |y-r| := by
    by_contra! hu
    exact h (show y ∈ ball r δ by rw [mem_ball,dist_eq_norm,Real.norm_eq_abs]; exact hu) hm
  calc
    _ ≤ |C|+1 := (hC y hm).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    _ = (|C|+1)/δ^(2*l+1)*δ^(2*l+1) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

end Expansion

end CLRT.Annulus

