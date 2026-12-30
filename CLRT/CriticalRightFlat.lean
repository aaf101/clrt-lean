module

public import CLRT.CriticalBoundaryMatch
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential flatness strictly above the threshold scale in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra CLRT.Kummer
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {α η D ν ε v x q c d : ℝ} {z : ℂ}

private theorem strip_above (h : CriticalBranch V s) (hη : 0 < η)
    (hi : ∀ t ∈ Icc η (2*η), 1 + (t:ℂ) ∈ V) :
    ∃ p ∈ Ioo (0:ℝ) (1/2), ∀ t ∈ Icc η (2*η),
      -1+p ≤ (s (1+(t:ℂ))).re ∧ (s (1+(t:ℂ))).re ≤ -p := by
  let f := fun t : ℝ => (s (1+(t:ℂ))).re
  have hc : ContinuousOn f (Icc η (2*η)) :=
    Complex.continuous_re.comp_continuousOn
      (h.analytic.continuousOn.comp (f := fun t : ℝ => 1+(t:ℂ)) (by fun_prop) hi)
  have hne := nonempty_Icc.mpr (show η ≤ 2*η by linarith)
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hl : -1 < f t := by
    have hh : ((1+t:ℝ):ℂ) ∈ V := by simpa using hi t ht
    simpa [f] using h.rising (1+t) hh (by linarith [ht.1])
  have hr : f u < 0 := (h.strip _ (hi u hu)).2
  refine ⟨min (1/4) (min (1+f t) (-f u)),⟨by simp;constructor <;> linarith,
    (min_le_left _ _).trans_lt (by norm_num)⟩,?_⟩
  intro r hr
  constructor
  · exact le_trans (by linarith [(min_le_right (1/4) _).trans (min_le_left (1+f t) (-f u))]) (ht' hr)
  · exact (hu' hr).trans (by linarith [(min_le_right (1/4) _).trans (min_le_right (1+f t) (-f u))])


private theorem flat_above (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : α = alphaZero)
    (h : CriticalBranch V s)
    (hw : Solution V (Laplace.C₀ n hα) s w 1 D ((n:ℝ)+1) ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hb : ∀ z ∈ V, 3/4 ≤ z.re ∧ ‖z‖ ≤ 3/2) (hη : 0 < η)
    (hi : ∀ t ∈ Icc η (2*η), 1 + (t:ℂ) ∈ V) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop,
      ∀ t ∈ Icc η (2*η), ∀ U ∈ Icc (0:ℝ) q, let z := 1+(t:ℂ)
      ‖boundaryWeight (s z) z (knownCritical n α q) (exponent ((n:ℝ)+1) z) (w z) v D q U‖ ≤
        M*Real.exp (-min (D*q) (v*U*z.re)/2 + M*Real.sqrt q) := by
  obtain ⟨p,hp,hs⟩ := strip_above h hη hi
  have hd' : D ∈ Ioo (0:ℝ) 1 := ⟨hD.1,hD.2.trans_lt (by norm_num)⟩
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans_lt (by norm_num)⟩
  have ha : (0:ℝ) < 1/4 := by norm_num
  have hS : (0:ℝ) < 3/2 := by norm_num
  obtain ⟨W,hW,hb'⟩ := hw.growth
  obtain ⟨C,hC,hu⟩ := outer_density_bound n hα hd' hv' hW.le he ha hS hp
  obtain ⟨K,hK,hv''⟩ := angular_outer n hα hd' hv' he hW.le ha hS
  obtain ⟨M,hM,hm⟩ := flat_error hC hK ha
  refine ⟨M,hM,?_⟩
  filter_upwards [hu] with q hq
  intro t ht' U hU z
  have hz : z ∈ V := hi t ht'
  have hl : D + 1/4 ≤ z.re := by linarith [hD.2,(hb z hz).1]
  have hω : 1/4 ≤ (exponent ((n:ℝ)+1) z).re := by
    simp only [exponent,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [(hb z hz).1,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨hs₀,hs₁⟩ := hs t ht'
  have hsmall := (h.small z hz).le
  specialize hq (s z) z (exponent ((n:ℝ)+1) z) hsmall hs₀ hs₁ hl (hb z hz).2 hω (w z)
    (hw.cont z hz) (hb' z hz)
  rw [(threshold_regimes hα).2.1.mp ht] at hq
  obtain ⟨hcont,houter⟩ := hq (hw.equation z hz) U hU
  have herr := hv'' hsmall (lt_of_lt_of_le (by linarith [hp.1]) hs₀) (h.strip z hz).2
    hl (hb z hz).2 hω (w z) (hw.cont z hz) (hb' z hz) q U hU hcont
  exact hm (hU.1.trans hU.2) herr houter


private theorem flat_drop {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hD : 8*ρ ≤ D) (hv : 8*ρ ≤ v) (hq : 0 ≤ q) (hb : (2*M/ρ)^2 ≤ q)
    (hz : z.re ∈ Icc 1 (1+ρ)) {U : ℝ} (hU : q/2 ≤ U) {x : ℂ}
    (hx : ‖x‖ ≤ M*Real.exp (-min (D*q) (v*U*z.re)/2 + M*Real.sqrt q)) :
    ‖Complex.exp (z*q/2) * x‖ ≤ M*Real.exp (q/2-ρ*q) := by
  have ht : 2*M/ρ ≤ Real.sqrt q := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*M/ρ by positivity)]
    exact Real.sqrt_le_sqrt hb
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp ht) (Real.sqrt_nonneg q)
  have hs' : 2 * M * Real.sqrt q ≤ ρ * q := by
    rw [mul_right_comm (Real.sqrt q), ← sq,Real.sq_sqrt hq] at hs
    rwa [mul_comm ρ]
  have hm : 4*ρ*q ≤ min (D*q) (v*U*z.re) := by
    refine le_min (mul_le_mul_of_nonneg_right (by linarith) hq) ?_
    have hu : 0 ≤ U := (by positivity : 0 ≤ q/2).trans hU
    have hu' : 0 ≤ v := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hv hu, mul_le_mul_of_nonneg_left hU hρ.le,
      mul_le_mul_of_nonneg_left hz.1 (mul_nonneg hu' hu)]
  rw [norm_mul,Complex.norm_exp,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_right hz.2 hq]


/-- A compact segment to the right of one provides exponential flatness. -/
theorem renorm_W_flat (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : α = alphaZero)
    (h : CriticalBranch V s)
    (hw : Solution V (Laplace.C₀ n hα) s w 1 D ((n:ℝ)+1) ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hb : ∀ z ∈ V, 3/4 ≤ z.re ∧ ‖z‖ ≤ 3/2) (hη : 0 < η)
    (hi : ∀ t ∈ Icc η (2*η), 1 + (t:ℂ) ∈ V)
    {ρ : ℝ} (hρ : 0 < ρ) (hρD : 8*ρ ≤ D) (hρv : 8*ρ ≤ v) (hηρ : 2*η ≤ ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : ℝ in atTop,
      ∀ t ∈ Icc η (2*η), ∀ d ∈ Icc (0:ℝ) (q/2), let z := 1+(t:ℂ)
      ‖renorm (s z) v (W s w ((n:ℝ)+1) D z q (knownCritical n α q) d)‖ ≤
        K*Real.exp (q/2-ρ*q) := by
  obtain ⟨M,hM,hm⟩ := flat_above n hα ht h hw hv he hD hb hη hi
  refine ⟨4*M,by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (0:ℝ),eventually_ge_atTop ((2*M/ρ)^2)] with q hm hq hq'
  intro t ht' d hd z
  have hz : z ∈ V := hi _ ht'
  have ht₀ := hη.trans_le ht'.1
  have hz' : z.re ∈ Icc 1 (1+ρ) := by
    simp only [z,Complex.add_re,Complex.one_re,Complex.ofReal_re,mem_Icc]
    constructor <;> linarith [ht'.2]
  have hs : -1 < (s z).re := by
    have hh : ((1+t:ℝ):ℂ) ∈ V := by simpa using hi t ht'
    simpa [z] using h.rising (1+t) hh (by linarith)
  have hs' : ‖s z+1‖ ≤ 2 := by
    rw [show s z+1=s z+1/2+1/2 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_one,Complex.norm_ofNat]
    linarith [h.small z hz]
  have hc := critical_positive n hα q
  have hd' : d ∈ Icc 0 (q+knownCritical n α q) := ⟨hd.1,by linarith [hd.2]⟩
  have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.trans (by norm_num)⟩
  obtain ⟨hU,heU⟩ := boundaryU_mem hc hq hd'
  have hU' := flat_drop hρ hM hρD hρv hq hq' hz' (show q/2 ≤ _ by linarith [hd.2])
    (hm _ ht' _ hU)
  have hq'' := flat_drop hρ hM hρD hρv hq hq' hz' (half_le_self hq) (hm _ ht' _ ⟨hq,le_rfl⟩)
  rw [renorm_W_match h hw hv he hD (by positivity) hb hz hs hq hc.le hd.1,
    mixedJ_boundary hc hq hd' hv',mixedJ_reference hc.le hq hv',norm_mul]
  refine (mul_le_mul hs' ((norm_sub_le _ _).trans (add_le_add hU' hq'')) (norm_nonneg _)
    (by norm_num)).trans_eq ?_
  ring

end CLRT.ABC
