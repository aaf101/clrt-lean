module

public import CLRT.SectorMoment
public import CLRT.SectorContourDefs
public import CLRT.SectorRadialMass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Metric Set
namespace CLRT.Sector

/-- Unit directions and bounded second semiaxes on the two end segments. -/
def parameters (K : ℝ) : Set (ℂ × ℂ) :=
  sphere (0:ℂ) 1 ×ˢ closedBall (0:ℂ) K

theorem parameters_compact (K : ℝ) : IsCompact (parameters K) :=
  (isCompact_sphere _ _).prod (isCompact_closedBall _ _)

def nearAmplitude (n : ℕ) (u : ℝ × ℂ × ℂ) :=
  (Complex.sqrt (1 - (u.2.1 * (u.1:ℂ))^2))^(n+1) *
    g n (u.2.2^2 * (1 - (u.2.1 * (u.1:ℂ))^2))

def farAmplitude (n : ℕ) (u : ℝ × ℂ × ℂ) :=
  g n (u.2.2^2 * (u.2.1 * (u.1:ℂ))^2) / Complex.sqrt (1 - (u.2.1 * (u.1:ℂ))^2)

private theorem valid_arg {K : ℝ} {u : ℝ × ℂ × ℂ}
    (hu : u ∈ Icc (0:ℝ) (1/2) ×ˢ parameters K) :
    1 - (u.2.1 * (u.1:ℂ))^2 ∈ Complex.slitPlane := by
  have hp : ‖u.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hu.2.1
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re,Complex.one_re,sub_pos]
  apply (Complex.re_le_norm _).trans_lt
  rw [norm_pow,norm_mul,hp,one_mul,Complex.norm_real,Real.norm_of_nonneg hu.1.1]
  nlinarith [hu.1.1,hu.1.2]

private theorem root_cont (K : ℝ) :
    ContinuousOn (fun u : ℝ × ℂ × ℂ => Complex.sqrt (1-(u.2.1 * (u.1:ℂ))^2))
      (Icc (0:ℝ) (1/2) ×ˢ parameters K) :=
  Complex.continuousOn_sqrt.comp
    (f := fun u : ℝ × ℂ × ℂ => 1 - (u.2.1 * (u.1:ℂ))^2)
    (by fun_prop) (fun _ hu => valid_arg hu)


private theorem near_cont (n : ℕ) (K : ℝ) :
    ContinuousOn (nearAmplitude n) (Icc (0:ℝ) (1/2) ×ˢ parameters K) := by
  have hg : Continuous (g n) := continuous_iff_continuousAt.mpr
    (fun x => (g_analytic n x).continuousAt)
  apply ((root_cont K).pow (n+1)).mul
  exact hg.comp_continuousOn (by fun_prop)

private theorem far_cont (n : ℕ) (K : ℝ) :
    ContinuousOn (farAmplitude n) (Icc (0:ℝ) (1/2) ×ˢ parameters K) := by
  have hg : Continuous (g n) := continuous_iff_continuousAt.mpr
    (fun x => (g_analytic n x).continuousAt)
  unfold farAmplitude
  refine ContinuousOn.div ?_ (root_cont K) ?_
  · exact hg.comp_continuousOn (by fun_prop)
  · intro u hu he
    apply Complex.slitPlane_ne_zero (valid_arg hu)
    exact (sqrt_sq _).symm.trans (by rw [he]; norm_num)


open Real

/-- The endpoint at x=0 in `eq:continuation-sectors`. -/
theorem near_uniform (n : ℕ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ p ∈ parameters K,
      ‖(↑(√(2/π)) : ℂ) * edgeAverage 0 R (nearAmplitude n) p - g n (p.2^2)‖ ≤ ε := by
  have hc : 0 < √(2/π) := by positivity
  filter_upwards [edge_uniform 0 (parameters_compact K) (near_cont n K)
    (div_pos hε hc)] with R hR
  intro p hp
  have hz : nearAmplitude n (0,p) = g n (p.2^2) := by simp [nearAmplitude]
  have he : (↑(√(2/π)) : ℂ) * (↑(halfMoment 0) * nearAmplitude n (0,p)) = g n (p.2^2) := by
    rw [hz, ← mul_assoc, ← Complex.ofReal_mul, halfMoment_zero, Complex.ofReal_one, one_mul]
  rw [← he,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  exact (le_div_iff₀' hc).mp (hR p hp)

/-- The endpoint at x=1 in `eq:continuation-sectors`, after extracting λ. -/
theorem far_uniform (n : ℕ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ p ∈ parameters K,
      ‖edgeAverage (n+2) R (farAmplitude n) p - 1‖ ≤ ε := by
  filter_upwards [edge_uniform (n+2) (parameters_compact K) (far_cont n K) hε] with R hR
  intro p hp
  have h := hR p hp
  have hz : farAmplitude n (0,p) = g n 0 := by simp [farAmplitude]
  have he : (↑(halfMoment (n+2)) : ℂ) * g n 0 = 1 := (mul_comm _ _).trans (g_zero n)
  rwa [hz,he] at h

end CLRT.Sector
