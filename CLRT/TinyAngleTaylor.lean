module

public import CLRT.TinyAngleChart
public import CLRT.TinyAnglePolynomial
public import CLRT.SingularitySeries

/-! Taylor approximation for the symmetrized curve, `eq:tiny-angle`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace CLRT.AngularMixture
open Singularity

private def trunc (a : ℕ → ℂ) (n : ℕ) (z : ℂ) := ∑ j ∈ Finset.range n, a j * z^j

private theorem trunc_bound (n : ℕ) {F : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ F (closedBall 0 r))
    (hb : ∀ z ∈ closedBall (0:ℂ) r, ‖F z‖ ≤ Real.exp 1)
    {z : ℂ} (hz : ‖z‖ ≤ r/2) :
    ‖F z - trunc (coeff F 0) n z‖ ≤ 2*Real.exp 1*(‖z‖/r)^n := by
  have h : HasSum (fun j => coeff F 0 j * z^j) (F z) := by
    simpa using coeff_series ha (mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self hr)))
  have ht := (hasSum_nat_add_iff' n).mpr h
  have hu : ‖z‖/r ≤ 1/2 := by rw [div_le_iff₀ hr]; linarith
  have hs := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ ‖z‖/r)
    (by linarith)).mul_left (Real.exp 1*(‖z‖/r)^n)
  refine (ht.norm_le_of_bounded hs ?_).trans ?_
  · intro i
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (coeff_bound hr ha hb _) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← pow_add, add_comm n i, div_pow]
    ring
  · have hinv : (1-‖z‖/r)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖z‖/r)]
      linarith
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)

private theorem trunc_even (a : ℕ → ℂ) (z : ℂ) (m : ℕ) :
    (trunc a (2*m) z + trunc a (2*m) (-z))/2 =
      ∑ j ∈ Finset.range m, a (2*j) * (z^2)^j := by
  induction m with
  | zero => simp [trunc]
  | succ m ih =>
    unfold trunc at *
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun j => a j * (-z)^j),
      Finset.sum_range_succ (fun j => a j * (-z)^j), Finset.sum_range_succ _ m,
      pow_succ (-z),pow_succ z, pow_mul z, pow_mul (-z), neg_sq]
    linear_combination ih

private def scaled (a : ℕ → ℂ) (m : ℕ) (Δ : ℝ) (i : Fin m) : ℂ :=
  a (2*(i.val+1)) * (Δ:ℂ)^i.val

private theorem trunc_poly (a : ℕ → ℂ) (ha : a 0 = 0) (m : ℕ) {Δ v : ℝ}
    (hΔ : 0 < Δ) (hv : 0 ≤ v) :
    (trunc a (2*(m+1)) (Real.sqrt v) + trunc a (2*(m+1)) (-Real.sqrt v))/2 =
      (v:ℂ) * anglePoly (scaled a m Δ) (v/Δ) := by
  rw [trunc_even, ← Complex.ofReal_pow, Real.sq_sqrt hv, Finset.sum_range_succ',
    Nat.mul_zero, ha, zero_mul, add_zero, Finset.sum_range]
  unfold anglePoly scaled
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_div, div_pow, pow_succ]
  have hne : (Δ:ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  field_simp

private theorem even_bound (m : ℕ) {F : ℂ → ℂ} (h0 : F 0 = 0) {r : ℝ}
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ F (closedBall 0 r))
    (hb : ∀ z ∈ closedBall (0:ℂ) r, ‖F z‖ ≤ Real.exp 1)
    {Δ v : ℝ} (hΔ : 0 < Δ) (hv : 0 < v) (ht : Real.sqrt v ≤ r/2) :
    ‖(F (Real.sqrt v) + F (-Real.sqrt v))/2/(v:ℂ) -
      anglePoly (scaled (coeff F 0) m Δ) (v/Δ)‖ ≤
      2*Real.exp 1*(v/r^2)^(m+1)/v := by
  let z : ℂ := Real.sqrt v
  have hn : ‖z‖ = Real.sqrt v := by simp [z]
  have hp := trunc_bound (2*(m+1)) hr ha hb (hn.trans_le ht)
  have hm := trunc_bound (2*(m+1)) hr ha hb
    ((norm_neg z).trans_le (hn.trans_le ht))
  rw [norm_neg] at hm
  have hzero : coeff F 0 0 = 0 := by simp [coeff,h0]
  let P := trunc (coeff F 0) (2*(m+1))
  have heq : (F z + F (-z))/2/(v:ℂ) - anglePoly (scaled (coeff F 0) m Δ) (v/Δ) =
      ((F z - P z) + (F (-z) - P (-z)))/2/(v:ℂ) := by
    have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hpoly : (P z + P (-z))/2 = (v:ℂ) * anglePoly (scaled (coeff F 0) m Δ) (v/Δ) :=
      trunc_poly _ hzero m hΔ hv.le
    field_simp
    linear_combination 2*hpoly
  rw [heq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hv.le, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ hv.le
  have hsum := (norm_add_le _ _).trans (add_le_add hp hm)
  rw [pow_mul,div_pow,hn,Real.sq_sqrt hv.le] at hsum
  unfold P
  linarith

/-- Error constant after rescaling the chart to [0,2]. -/
def angleError (m : ℕ) : ℝ := 2*Real.exp 1*16^(m+1)*2^m

/-- `eq:tiny-angle`. The approximating polynomial and pointwise error
after dividing the signed gain by the squared angle. -/
theorem signedGain_approx {k : ℕ} (ψ φ : Test (Columns k)) (V : Fin k → ℝ)
    (h0 : signedGain ψ φ V 0 = 0) (m : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (hs : 128*(1+Q V)*Δ ≤ 1) :
    ∃ a : Fin m → ℂ, ∀ v ∈ Ioc (0:ℝ) (2*Δ),
      ‖(↑(signedGain ψ φ V v / v) : ℂ) - anglePoly a (v/Δ)‖ ≤
        angleError m * ((1+Q V)^(m+1) * Δ^m) := by
  have hz := curveGain_signed ψ φ V (left_mem_Icc.mpr zero_le_one)
  rw [h0, Complex.ofReal_zero,Real.sqrt_zero,Complex.ofReal_zero,neg_zero] at hz
  have hzero : curveGain ψ φ V 0 = 0 := by linear_combination hz
  have hq := Q_nonneg V
  obtain ⟨r,hr,he,ha,hb⟩ := curveGain_disk ψ φ V
  refine ⟨scaled (coeff (curveGain ψ φ V) 0) m Δ,fun v hv => ?_⟩
  have hu : v ≤ 1 := hv.2.trans (by nlinarith [mul_nonneg hq hΔ.le])
  have ht : Real.sqrt v ≤ r/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,hv.2.trans ?_⟩
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 16*(1+Q V))).mp
    linarith
  have h := even_bound m hzero hr ha hb hΔ hv.1 ht
  rw [curveGain_signed ψ φ V ⟨hv.1.le,hu⟩, ← Complex.ofReal_div] at h
  refine h.trans ?_
  have heq : v/r^2 = 16*(1+Q V)*v := by
    rw [div_eq_iff (by positivity)]
    linear_combination -v * he
  rw [heq, mul_pow, pow_succ v]
  have hv' := hv.1
  calc
    _ = 2*Real.exp 1*(16*(1+Q V))^(m+1)*v^m := by field_simp
    _ ≤ 2*Real.exp 1*(16*(1+Q V))^(m+1)*(2*Δ)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv'.le hv.2 m) (by positivity)
    _ = _ := by unfold angleError; rw [mul_pow, mul_pow]; ring

end CLRT.AngularMixture
