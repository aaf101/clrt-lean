module

public import CLRT.CriticalGainLag
public import CLRT.GainTailWeight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.ABC
open AngularMixture FirstOrder Volterra

variable {n k : ℕ} {C : Coordinates} {α x : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R P : ℝ}

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D ρ ξ t : ℝ} {z : ℂ}

variable {K : ℂ → ℝ → ℝ → ℂ} {M : ℝ}

/-- Common majorant in the mean vector. -/
def radialGain (M ρ : ℝ) (W : Fin k → ℝ) :=
  M * (1+Q W)^2 * Real.exp (ρ*Q W)

theorem radialGain_nonneg (hM : 0 ≤ M) (ρ : ℝ) (W : Fin k → ℝ) :
    0 ≤ radialGain M ρ W := by
  unfold radialGain
  positivity

theorem radialGain_integrable (M : ℝ) (hρ : ρ < 0) :
    Integrable (radialGain (k := k) M ρ) := by
  let a := -ρ/2
  have ha : 0 < a := by unfold a; linarith
  have hi : Integrable (fun W : Fin k → ℝ => Real.exp (-a * Q W)) := by
    have h := Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
      (f := fun _ t => Real.exp (-(a/2) * t^2)) (fun _ => integrable_exp_neg_mul_sq (half_pos ha))
    have he (W : Fin k → ℝ) : -a * Q W = -(a/2) * ∑ i, W i^2 := by
      unfold Q colSq
      ring
    simpa only [volume_pi,he,Finset.mul_sum,Real.exp_sum] using h
  refine ((hi.const_mul (Real.exp a * (2/a^2))).mono'
    (f := fun W => (1+Q W)^2*Real.exp (ρ*Q W))
    (by unfold Q colSq; fun_prop) (ae_of_all _ fun W => ?_)).const_mul M |>.congr
      (ae_of_all _ fun W => by dsimp [radialGain];ring)
  have hq := Q_nonneg W
  have he := Real.pow_div_factorial_le_exp (a*(1+Q W)) (by positivity) 2
  rw [mul_pow] at he
  norm_num at he
  rw [Real.norm_of_nonneg (by positivity)]
  have h : (1+Q W)^2 ≤ Real.exp (a*(1+Q W))*(2/a^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm _ (2/a^2),← Real.exp_add,mul_right_comm (Real.exp a),← Real.exp_add]
  unfold a
  ring_nf

def AngleBound (ψ φ : Test (Columns k)) (K : ℂ → ℝ → ℝ → ℂ) (v M ρ : ℝ) (z : ℂ) :=
  ∀ W : Fin k → ℝ, ∀ x ∈ Icc (0:ℝ) v,
    ‖gainAngle ψ φ K W z x‖ ≤ radialGain M ρ W ∧
    ‖gainAngle ψ φ K W z x - gainAngle ψ φ K W z 0‖ ≤ radialGain M ρ W * x

theorem gainAngle_measurable (hf : Rates.feasible C n hα ψ)
    (hm : Measurable (Function.uncurry (K z))) :
    Measurable (fun p : (Fin (n+2) → ℝ) × ℝ => gainAngle ψ (clrtLevel n hα).1 K p.1 z p.2) :=
  (Complex.measurable_ofReal.comp (edgeRatio_measurable hf)).mul
    (hm.comp ((show Measurable (fun p : (Fin (n+2) → ℝ) × ℝ => Q p.1) by
      unfold Q colSq; fun_prop).prodMk measurable_snd))

private theorem angle_bound (hf : Rates.feasible C n hα ψ) (hv : v ∈ Ioo (0:ℝ) 1)
    (hM : 0 < M) (hb : ∀ P ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) v,
        ‖K z P x‖ ≤ M * Real.exp (ρ*P) ∧
        ‖K z P x - K z P 0‖ ≤ M * Real.exp (ρ*P) * x) :
    AngleBound ψ (clrtLevel n hα).1 K v ((1+2*angleError 1)*M) ρ z := by
  intro W x hx
  let g (y : ℝ) := (edgeRatio ψ (clrtLevel n hα).1 W y : ℂ)
  have hq := Q_nonneg W
  have ha : 0 < angleError 1 := by unfold angleError; positivity
  have hg (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : ‖g y‖ ≤ (1+Q W)^2 := by
    obtain ⟨hp,hu⟩ := edgeRatio_mem hf W hy
    rw [show g y = _ from rfl,Complex.norm_real,Real.norm_of_nonneg hp]
    nlinarith
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hv.2.le⟩
  obtain ⟨hk,hd⟩ := hb _ hq x hx
  constructor
  · rw [gainAngle,norm_mul]
    refine (mul_le_mul (hg _ hx') hk (norm_nonneg _) (sq_nonneg _)).trans ?_
    unfold radialGain
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha.le hM.le) (sq_nonneg (1+Q W)))
      (Real.exp_pos (ρ*Q W)).le]
  rcases hx.1.eq_or_lt with he|hp
  · simp [← he]
  have he : ‖g x-g 0‖ ≤ 2*angleError 1*x*(1+Q W)^2 := by
    simp only [g, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact edgeRatio_error hf W ⟨hp,hx'.2⟩
  change ‖g x * K z (Q W) x - g 0 * K z (Q W) 0‖ ≤ _
  rw [show g x * K z (Q W) x - g 0 * K z (Q W) 0 =
      (g x-g 0)*K z (Q W) x + g 0*(K z (Q W) x-K z (Q W) 0) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,radialGain]
  exact (add_le_add (mul_le_mul he hk (norm_nonneg _) (by positivity))
    (mul_le_mul (hg _ (left_mem_Icc.mpr zero_le_one)) hd (norm_nonneg _)
      (sq_nonneg _))).trans_eq (by ring)

theorem gainAngle_bounds (hf : Rates.feasible C n hα ψ)
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z : ℂ in 𝓝 1, ∀ r : ℝ,
      (r = ρ ∨ ∃ t : ℝ, z = t ∧ D < t ∧ r = 1-1/t) →
      AngleBound ψ (clrtLevel n hα).1 (fun z => H s w ν D z (n+2)) v M r z := by
  obtain ⟨B,hB,hb⟩ := critical_H_bounds h hw hd hν hv he (n+2) hρ
  refine ⟨(1+2*angleError 1)*B,by unfold angleError; positivity,?_⟩
  filter_upwards [hb] with z hz
  exact fun _ hr => angle_bound hf ⟨hv,Kummer.amplitude_radius hv he⟩ hB (hz _ hr)

end CLRT.ABC
