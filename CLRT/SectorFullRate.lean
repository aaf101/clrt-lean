module
public import CLRT.SectorMiddleRate
public import CLRT.SectorEstimate
import all CLRT.SectorEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp


@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate
namespace CLRT.Sector

/-- The integral A in `eq:continuation-sectors`, after t = x², with z = √c.
The second argument X is the squared semiaxis, and may vanish. -/
def amplitude (n : ℕ) (z X : ℂ) : ℂ :=
  (↑(Real.sqrt (2/Real.pi)) : ℂ) * z * ∫ x in (0:ℝ)..1,
      Complex.exp (-(z^2)*(x:ℂ)^2/2) * (↑(Real.sqrt (1-x^2)) : ℂ)^(n+1) *
        g n (X*(1-(x:ℂ)^2))

theorem amplitude_eq (n : ℕ) (z w : ℂ) : ellipsoid n (z,w) = amplitude n z (w^2) * w^(n+1) := by
  rw [ellipsoid_integral,amplitude,mul_right_comm _ (w^(n+1))]

private theorem rate (n : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ q : ℂ, ‖q‖ = 1 → 0 ≤ q.re → 0 ≤ q.im →
      ∀ w : ℂ, ‖w‖ ≤ K →
      let z := (R:ℂ)*q
      ‖amplitude n z (w^2) - g n (w^2) - lambda n z‖ ≤ C/R^2 * (1 + ‖lambda n z‖) := by
  obtain ⟨A,hA,ha⟩ := near_rate n K
  obtain ⟨B,hB,hb⟩ := far_rate n K
  let C := 2*(A+B+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [middle_rate n hK,eventually_gt_atTop (0:ℝ)] with R hm hR
  intro q hq hr him w hw z
  have hle (X : ℝ) (hx : X ≤ A+B+1) : X/R^2 ≤ C/R^2/2 := by
    rw [div_right_comm,show C/2 = A+B+1 by unfold C; ring]
    exact div_le_div_of_nonneg_right hx (sq_nonneg _)
  have hp : ‖conj q‖ = 1 := by rw [RCLike.norm_conj,hq]
  have he : ‖Complex.I*conj q‖ = 1 := by rw [norm_mul,Complex.norm_I,hp,one_mul]
  have hz : z*conj q = R := by
    rw [show z = R*q by rfl,mul_assoc,Complex.mul_conj',hq]; simp
  have hnz : z ≠ 0 := left_ne_zero_of_mul (hz ▸ (by exact_mod_cast hR.ne') : z*conj q ≠ 0)
  have hi : z*(Complex.I*conj q) = Complex.I*R := by rw [mul_left_comm,hz]
  have hd : Differentiable ℂ (g n) := fun x => (g_analytic n x).differentiableAt
  have hd' := deform n (g n) hd z w hp (by simpa using hr) (by simpa using him)
  have hw' := mem_closedBall_zero_iff.mpr hw
  have h₁ := (ha R hR (_,w) ⟨mem_sphere_zero_iff_norm.mpr hp,hw'⟩).trans (hle A (by linarith))
  have h₂ := (hb R hR (_,w) ⟨mem_sphere_zero_iff_norm.mpr he,hw'⟩).trans (hle B (by linarith))
  have h₃ := (hm q hq hr him w hw).trans (mul_le_mul_of_nonneg_right (hle 1 (by linarith))
    (show 0 ≤ 1 + ‖lambda n z‖ by positivity))
  rw [amplitude,hd',mul_add,mul_add]
  rw [mul_assoc _ z (firstEdge ..),first_edge_eq n R z _ w hz]
  simpa only [one_mul,mul_one,norm_one] using
    collect_terms (W := 1) h₁ (last_edge_eq n R z _ w hnz hi) h₂ h₃

private theorem dir_sqrt {c : ℂ} (hi : 0 ≤ c.im) (h : 0 < ‖Complex.sqrt c‖) :
    let q := Complex.sqrt c / ↑‖Complex.sqrt c‖
    ‖q‖ = 1 ∧ 0 ≤ q.re ∧ 0 ≤ q.im := by
  dsimp only
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_self h.ne',
    Complex.div_ofReal_re,Complex.div_ofReal_im]
  unfold Complex.sqrt
  rw [Complex.cpow_inv_two_re,Complex.cpow_inv_two_im_eq_sqrt hi]
  exact ⟨rfl,div_nonneg (Real.sqrt_nonneg _) h.le,div_nonneg (Real.sqrt_nonneg _) h.le⟩


/-- Appendix B.1, `eq:continuation-sectors`. Quantitative estimate on the entire
closed upper half-plane. The constants are uniform over the second disk,
including its center. The square root uses the branch with arguments in [0,π/2]. -/
theorem continuation_sectors (n : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ c : ℂ, H ≤ ‖c‖ → 0 ≤ c.im →
      ∀ X : ℂ, ‖X‖ ≤ K →
      ‖amplitude n (Complex.sqrt c) X - g n X - lambda n (Complex.sqrt c)‖ ≤
        C * (1 + ‖lambda n (Complex.sqrt c)‖) / ‖c‖ := by
  obtain ⟨C,hC,h⟩ := rate n (Real.sqrt_pos.2 hK)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨C,T^2+1,hC,by positivity,?_⟩
  intro c hc hi X hx
  have hs (y : ℂ) : ‖Complex.sqrt y‖^2 = ‖y‖ := by rw [←norm_pow,sqrt_sq]
  have he (y : ℂ) : ‖Complex.sqrt y‖ = √‖y‖ := by
    conv => rhs; rw [←hs y, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hh,hr⟩ := hT ‖Complex.sqrt c‖ (by
    rw [he]; exact Real.le_sqrt_of_sq_le (by linarith))
  obtain ⟨hq,hr',hi'⟩ := dir_sqrt hi hr
  have h' := hh _ hq hr' hi' (Complex.sqrt X) ((he X).trans_le (Real.sqrt_le_sqrt hx))
  dsimp only at h'
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),sqrt_sq,hs,div_mul_eq_mul_div] at h'

end CLRT.Sector
