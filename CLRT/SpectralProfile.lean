module

public import CLRT.SpectralMode
public import CLRT.SpectralEnergy
public import CLRT.SpectralGap
public import CLRT.SpectralSign
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Set Topology
namespace CLRT.Scale

variable {M C : ℝ} {f : ℂ × ℂ → ℂ}

private theorem normal_zero (h : Evolution M f) : logProfile f 0 0 = 1 := by
  simp [logProfile,Nuisance.realPart,h.normal]

private theorem time_four (h : Evolution M f) {lam : ℝ}
    (he : logProfile f (Real.log 4) 0 = Real.exp ((-1/2-lam)*Real.log 4)) :
    f (4,0) = (((4:ℝ)^(-1/2-lam) : ℝ) : ℂ) := by
  have hr := h.realPDE.real 4 (by norm_num) 0
  simp only [Complex.ofReal_ofNat,Complex.ofReal_zero] at hr
  rw [← hr,Real.rpow_def_of_pos (by norm_num),mul_comm (Real.log _)]
  simp only [logProfile, Real.exp_log (by norm_num : (0:ℝ)<4),ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,Real.exp_zero,one_mul] at he
  exact congrArg Complex.ofReal he

private theorem profile_eq (h : Evolution M f) (x : ℝ) :
    f (1,x) = ((1*Real.exp (-(x^2)/2)*logProfile f 0 x : ℝ) : ℂ) := by
  have hr := h.realPDE.real 1 one_pos x
  rw [Complex.ofReal_one] at hr
  rw [← hr,logProfile,Real.exp_zero,one_mul,← mul_assoc,← Real.exp_add,
    show -(x^2)/2+x^2/2 = 0 by ring, Real.exp_zero,one_mul]

private theorem profile_diff (h : Evolution M f) (C : ℝ) :
    DifferentiableAt ℂ (fun z => f (1,z)) (C:ℂ) := by
  have ho : IsOpen GaussianLimit.domain :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hh := h.holomorphic.differentiableAt (ho.mem_nhds
    (show ((1,C) : ℂ × ℂ) ∈ GaussianLimit.domain by simp [GaussianLimit.domain]))
  exact hh.comp (C:ℂ) (show DifferentiableAt ℂ (fun z : ℂ => ((1,z) : ℂ × ℂ)) C by fun_prop)


/-- The profile of `eq:profile` on [0,C]. Evenness recovers the other
half. The growth exponent depends only on C and precedes the quantifier
over all solutions of the time evolution equation. -/
theorem single_mode (hC : 1 < C) :
    ∃ M : ℝ, 3 < M ∧ ∀ f, Evolution M f → Dirichlet C f →
      ∃ lam : ℝ, (∀ s : ℝ, ∀ x ∈ Icc 0 C, logProfile f s x =
        Real.exp ((-1/2-lam)*s)*logProfile f 0 x) ∧
        (∀ x ∈ Icc (0:ℝ) C, deriv (deriv (logProfile f 0)) x - x*deriv (logProfile f 0) x =
          -2*lam*logProfile f 0 x) ∧
        ∃ L d : ℝ, 1+2*lam < L ∧ d ∈ Ioo (0:ℝ) 1 ∧
          (∀ z ∈ Icc (0:ℝ) d, logProfile f 0 z = 0 → gapInequality L (logProfile f 0) 0 z) ∧
          (∀ z ∈ Icc d C, logProfile f 0 z = 0 → logProfile f 0 C = 0 →
            gapInequality L (logProfile f 0) z C) := by
  obtain ⟨d,hd,L,hL,hg⟩ := spectral_gap hC
  obtain ⟨M,hM,hl⟩ := exists_between hL
  have hu (H : ℝ → ℝ → ℝ) (hh : Flow C M H) (hz : H 0 d = 0) :
      ∀ x ∈ Icc (0:ℝ) C, H 0 x = 0 :=
    hh.unique_slice (zero_lt_one.trans hC) hl
      ((hg (H 0) ((hh.space 0).of_le (by norm_num))).2.2 hz (hh.right 0))
  refine ⟨M,hM,?_⟩
  intro f hf hdir
  have h := hf.flow hdir
  obtain ⟨lam,hs,he,hM'⟩ := h.mode hC hd (normal_zero hf) hu
  have hp := hg (logProfile f 0) ((h.space 0).of_le (by norm_num))
  exact ⟨lam,hs,he,L,d,hM'.trans_lt hl,hd,hp.1,hp.2.1⟩


/-- Appendix D.4, `eq:profile`. The same growth exponent works for
every limit on the fixed interval. The eigenfunction is normalized at
zero, rather than in the weighted square norm. -/
theorem spectral_step (hC : 1 < C) : ∃ M : ℝ, 3 < M ∧ SpectralStep C M := by
  obtain ⟨M,hM,hu⟩ := single_mode hC
  refine ⟨M,hM,?_⟩
  intro f h hd
  have hv := h.flow hd
  obtain ⟨lam,hs,he,L,d,hl,h₀,ha,hb⟩ := hu f h hd
  obtain ⟨hp,hlam,hpos⟩ := spectral_sign hC h₀ hl _ (hv.space 0)
    (normal_zero h) (hv.left 0) (hv.right 0) he ha hb
  have hc := zero_lt_one.trans hC
  have h4 := hs (Real.log 4) 0 (left_mem_Icc.mpr hc.le)
  rw [normal_zero h,mul_one] at h4
  exact ⟨lam,1,logProfile f 0,hlam,time_four h h4,hc,hp,one_ne_zero,hpos,hv.right 0,
    hv.left 0,(hv.space 0).differentiable (by norm_num) C,
    spectral_flux (hv.space 0) he,profile_diff h C,fun x _ => profile_eq h x⟩

end CLRT.Scale
