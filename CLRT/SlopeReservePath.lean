module
public import CLRT.SlopeReserveFixed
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


private theorem band_one : band 1 = SlopeReserve.strip := by
  norm_num [band,SlopeReserve.strip]

private theorem block_one (s A : ℝ) : block 1 s A = SlopeReserve.accept s A := by
  unfold block SlopeReserve.accept
  rw [band_one]

private theorem fixed_iff :
    Calibrated n 1 m s A ↔ SlopeReserve.Calibrated n m s A := by
  refine ⟨Calibrated.fixed,fun h => ⟨le_rfl,?_,?_⟩⟩
  · rw [mass,band_one]
    exact h.equal
  rw [band_one]
  exact h.pos

theorem intercept_fixed (n : ℕ) (m s : ℝ) :
    intercept n 1 m s = SlopeReserve.intercept n m s := by
  by_cases he : ∃ A, Calibrated n 1 m s A
  · obtain ⟨A,h⟩ := he
    exact h.eq.trans h.fixed.eq.symm
  have hh : ¬∃ A, SlopeReserve.Calibrated n m s A := fun h => he
    ⟨_,fixed_iff.mpr h.choose_spec⟩
  rw [intercept,SlopeReserve.intercept,dite_eq_right he,dite_eq_right hh]

theorem new_fixed (n : ℕ) (α t s : ℝ) (ht : 0 < t) :
    new n α 0 (s*t^2) t = SlopeReserve.intercept n (target n α 0 t) s := by
  simp [new,start,newSlope,mul_div_cancel_right₀ _ (sq_pos_of_pos ht).ne',intercept_fixed]

theorem conditional_fixed (n : ℕ) (α a b s : ℝ) (ht : 0 < t) (hL : L ≤ t) :
    conditional n α 0 (s*t^2) L a b t =
      (SlopeReserve.acceptance n (Reserve.K n a (b*t)) (oldSlope n α t) (old n α t) +
       -SlopeReserve.acceptance n (Reserve.K n a (b*t)) s
         (SlopeReserve.intercept n (target n α 0 t) s)) / sphereF (0:Fin (n+2)) ((b*t)^2) := by
  have hg := SlopeReserve.K_cont n a (b*t)
  let O := SlopeReserve.accept (oldSlope n α t) (old n α t)
  let N := SlopeReserve.accept s (SlopeReserve.intercept n (target n α 0 t) s)
  let g := Function.uncurry (Reserve.K n a (b*t))
  have he : (fun p => change n α 0 (s*t^2) L t p * Reserve.K n a (b*t) p.1 p.2) =
      fun p => O.indicator g p - N.indicator g p := by
    ext p
    rw [change,ite_eq_left hL,new_fixed n α t s ht]
    simp only [start,ite_true,newSlope,mul_div_cancel_right₀ _ (sq_pos_of_pos ht).ne',
      block_one,sub_mul]
    change O.indicator 1 p * g p - N.indicator 1 p * g p = _
    simp only [←indicator_mul_left,Pi.one_apply,one_mul]
  rw [conditional,he,integral_sub (SlopeReserve.accept_int n hg _ _)
    (SlopeReserve.accept_int n hg _ _),← sub_eq_add_neg,
    ←(SlopeReserve.accept_eq n hg _ _).2,←(SlopeReserve.accept_eq n hg _ _).2]


/-- `sec:invariant` on the actual conditional gain, with the two
likelihood factors restored. Here `u` is the intermediate slope. -/
theorem path_derivatives (hg : SlopeReserve.Calibrated n (target n α 0 t) s A)
    (ht : 0 < t) (hL : L ≤ t) (a b : ℝ) :
    HasDerivAt (fun u => new n α 0 (u*t^2) t) (SlopeReserve.mean n s A) s ∧
    HasDerivAt (fun u => exp (-(a^2)/2)*conditional n α 0 (u*t^2) L a b t)
      (exp (-(a^2)/2) * (SlopeReserve.normalizer n s A *
        SlopeReserve.covariance n s A (fun d => Reserve.K n a (b*t) (A-s*d) d) /
        sphereF (0:Fin (n+2)) ((b*t)^2))) s := by
  refine ⟨hg.deriv.congr_of_eventuallyEq
    (Eventually.of_forall fun _ => new_fixed n α t _ ht),?_⟩
  have hd := hg.power_deriv (SlopeReserve.K_cont n a (b*t))
  let r := SlopeReserve.acceptance n (Reserve.K n a (b*t)) (oldSlope n α t) (old n α t)
  exact (((hd.const_add r).div_const (sphereF (0:Fin (n+2)) ((b*t)^2))).const_mul
    (exp (-(a^2)/2))).congr_of_eventuallyEq
    (Eventually.of_forall fun u => congrArg (exp (-(a^2)/2)*·)
      (conditional_fixed n α a b u ht hL))

theorem Fit.fixed_path (h : Fit n α 0 H t z E δ) (hz : 0 < z)
    (hu : (E+H)/t^2 ≤ z/2) (hs : s ∈ Icc (oldSlope n α t) (newSlope H t)) :
    let A := new n α 0 (s*t^2) t
    SlopeReserve.Calibrated n (target n α 0 t) s A ∧
      A-old n α t ∈ Icc (s-oldSlope n α t) (2*(s-oldSlope n α t)) ∧
      ∀ d ∈ SlopeReserve.strip, |A-s*d-z| ≤ (E+H)/t^2 := by
  intro A
  have ht := one_pos.trans_le h.time
  have h₀ : start 0 t = 1 := by simp [start]
  have hb (d) (hd : d ∈ SlopeReserve.strip) :
      |old n α t-oldSlope n α t*d-z| ≤ E/t^2 := h.old_bound d (by rw [h₀,band_one]; exact hd)
  have hc : SlopeReserve.Calibrated n (target n α 0 t)
      (oldSlope n α t) (old n α t) := by
    refine ⟨?_,fun d hd => ?_⟩
    · rw [target,h₀,mass,band_one]
      rfl
    exact (half_pos hz).trans_le (h.close (hb d hd)).1
  have he : s - oldSlope n α t ≤ H/t^2 :=
    (sub_le_self s h.low).trans hs.2
  have hp (d) (hd : d ∈ SlopeReserve.strip) :
      2*|s-oldSlope n α t| < old n α t-oldSlope n α t*d := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    rw [add_div] at hu
    have hs' := (abs_nonneg _).trans (hb d hd)
    have ht' : 0 < oldSlope n α t := by
      have hy : 0 < old n α t := by
        have hq := hc.pos _ hd
        linarith [mul_nonneg h.low (zero_le_one.trans hd.1)]
      unfold oldSlope
      positivity
    have hx : s ≤ H/t^2 := hs.2
    linarith only [hx,ht',hs',hu,(abs_le.mp (hb d hd)).1]
  obtain ⟨h₁,_,h₂⟩ := hc.shift hp
  have hbr := h₂ hs.1
  unfold A
  rw [new_fixed n α t s ht]
  refine ⟨h₁,hbr,fun d hd => ?_⟩
  have h₃ := mul_le_mul_of_nonneg_left hd.1 (sub_nonneg.mpr hs.1)
  have h₄ := mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr hs.1)
  rw [add_div,abs_le]
  constructor <;> nlinarith only [h₃,h₄,hbr.1,hbr.2,he,
    (abs_le.mp (hb d hd)).1,(abs_le.mp (hb d hd)).2]

/-- Uniform calibration, derivative and variance statements in
`sec:invariant`, simultaneously along the whole slope path. -/
theorem uniform_path (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hH : zStar hα^2 < H) :
    ∃ E k : ℝ, 0 < E ∧ 0 < k ∧ ∀ᶠ t : ℝ in atTop,
      oldSlope n α t < newSlope H t ∧
      ∀ s ∈ Icc (oldSlope n α t) (newSlope H t),
        let A := new n α 0 (s*t^2) t
        SlopeReserve.Calibrated n (target n α 0 t) s A ∧
        A-old n α t ∈ Icc (s-oldSlope n α t) (2*(s-oldSlope n α t)) ∧
        (∀ d ∈ SlopeReserve.strip, |A-s*d-zStar hα^2| ≤ E/t^2) ∧
        k ≤ SlopeReserve.normalizer n s A ∧ k ≤ SlopeReserve.variance n s A ∧
        HasDerivAt (fun u => new n α 0 (u*t^2) t) (SlopeReserve.mean n s A) s ∧
        ∀ L ≤ t, ∀ a b : ℝ,
          HasDerivAt (fun u => exp (-(a^2)/2)*conditional n α 0 (u*t^2) L a b t)
            (exp (-(a^2)/2) * (SlopeReserve.normalizer n s A *
              SlopeReserve.covariance n s A (fun d => Reserve.K n a (b*t) (A-s*d) d) /
              sphereF (0:Fin (n+2)) ((b*t)^2))) s := by
  have hz := sq_pos_of_pos (zStar_spec hα).1
  obtain ⟨E,δ,hE,hδ,he⟩ := geometry n hα
    (show (0:ℝ) ∈ Ico 0 (1/4) from ⟨le_rfl,by norm_num⟩) hH
  simp only [limit,zero_pow two_ne_zero,sub_zero,mul_one] at he
  obtain ⟨k,hk,hv⟩ := SlopeReserve.variance_uniform n (half_pos hz)
    (show zStar hα^2 / 2 ≤ 2*zStar hα^2 by linarith only [hz])
  have hu := ((tendsto_const_nhds (x:=E+H)).div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0))).eventually (gt_mem_nhds (half_pos hz))
  refine ⟨E+H,k,add_pos hE (hz.trans hH),hk,?_⟩
  filter_upwards [he,hu] with t h hu
  change (E+H)/t^2 < zStar hα^2 / 2 at hu
  have ht := one_pos.trans_le h.time
  refine ⟨sub_pos.mp ((div_pos hδ (sq_pos_of_pos ht)).trans_le h.inc),?_⟩
  intro s hs A
  obtain ⟨hc,ha,hb⟩ := h.fixed_path hz hu.le hs
  have hx := hv _ _ _ hc (fun d hd => by
    have hh := abs_le.mp ((hb d hd).trans hu.le)
    constructor <;> linarith only [hh.1,hh.2,hz])
  exact ⟨hc,ha,hb,hx.1,hx.2,(path_derivatives hc ht le_rfl 0 0).1,
    fun _ hl a b => (path_derivatives hc ht hl a b).2⟩

end CLRT.SlopeWindow

