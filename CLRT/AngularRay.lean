module

public import CLRT.AngularResum
public import CLRT.AngularSum
public import CLRT.AngularMixtureBoundary
import CLRT.SectorContourDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The original angular integral and the integral along the ray

The hyperbolic cosine is expanded on the original disk. The summed
endpoint errors retain the exponential rate on the entire ray.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
namespace CLRT.Kummer

/-- Analytic expression underlying the angular kernel in `lem:angular`.
The choice of sign in the square root drops out. -/
def kernel (l c : ℂ) (U : ℝ) (x : ℂ) :=
  Complex.exp (l * (c-U) * x / 2) * Complex.cosh (l * Complex.sqrt (c*U*x*(1-x)))

open scoped ComplexOrder in
theorem kernel_real (l : ℂ) {c U x : ℝ} (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hx : x ∈ Icc (0:ℝ) 1) : kernel l c U x = AngularMixture.KC l x c U := by
  have hp : 0 ≤ c*U*x*(1-x) := mul_nonneg (mul_nonneg (mul_nonneg hc hU) hx.1)
    (sub_nonneg.mpr hx.2)
  rw [kernel,AngularMixture.KC,Complex.ofReal_sub,← Complex.ofReal_mul c U,
    ← Complex.ofReal_mul _ x,← Complex.ofReal_one,← Complex.ofReal_sub 1 x,← Complex.ofReal_mul,
    Complex.sqrt_of_nonneg (by exact_mod_cast hp),Complex.ofReal_re]

/-- The finite-part integral at scale l from `lem:angular`. -/
def angularIntegral (s l c : ℂ) (w : ℕ → ℂ) (v U : ℝ) :=
  finitePart s v (fun x => amplitude s w x * kernel l c U x)

def ray (s l c : ℂ) (w : ℕ → ℂ) (v U : ℝ) :=
  l^s * finitePart s v (fun x => Complex.exp (-(U:ℂ)/2*l*x) * density s l c w (l*x))


variable {s l c : ℂ} {v R W ε T : ℝ} {w : ℕ → ℂ}

private def rawSum (s l c : ℂ) (w : ℕ → ℂ) (U : ℝ) (x : ℂ) :=
  (amplitude s w x * Complex.exp (l*c/2*x)) *
    Complex.cosh (l * Complex.sqrt (c*U*x*(1-x)))

private theorem rawSum_eq (s l c : ℂ) (w : ℕ → ℂ) (U : ℝ) (x : ℂ) :
    HasSum (fun j => rawTerm (U/2*l) (payload s (l*c/2) w) j x) (rawSum s l c w U x) := by
  refine rawTerm_cosh_of_sq (U/2*l) (l*c/2)
    (fun z => amplitude s w z * Complex.exp (l*c/2*z)) x ?_
  rw [mul_pow,Sector.sqrt_sq]
  ring

private theorem rawIntegral_eq (s l c : ℂ) (w : ℕ → ℂ) (v U : ℝ) :
    finitePart s v (fun x => Complex.exp (-(U/2*l)*x) * rawSum s l c w U x) =
      angularIntegral s l c w v U := by
  unfold angularIntegral
  congr 1
  funext x
  unfold kernel rawSum
  rw [← mul_assoc,mul_left_comm (Complex.exp _),← Complex.exp_add,
    show -(U/2*l)*x + l*c/2*x = l*(c-U)*x/2 by ring]
  ring


private theorem ray_eq (s l c : ℂ) (w : ℕ → ℂ) (v U : ℝ) :
    finitePart s v (fun x =>
      Complex.exp (-(U/2*l)*x) * (l^s * density s l c w (l*x))) = ray s l c w v U := by
  rw [ray,← finitePart_const_mul]
  congr 1
  funext x
  simp only [neg_mul,neg_div,mul_left_comm]

private theorem ray_sum (hv : 0 < v) (hR : v < R) (he : R*(1+Real.exp ε)<1)
    (hW : 0 ≤ W) (hs : ‖s+1/2‖ ≤ 1) (hs₀ : -1 < s.re) (hs' : s.re < 0) (hl : l ≠ 0)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) {C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (U : ℝ)
    (ha : ∀ j, AnalyticOnNhd ℂ (payload s (l*c/2) w j) (closedBall 0 R))
    (hb : ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖payload s (l*c/2) w j x‖ ≤ C*L^j) :
    HasSum (endpoint s (U/2*l) v (payload s (l*c/2) w))
      (ray s l c w v U - angularIntegral s l c w v U) := by
  have h₀ : s ≠ 0 := by intro h; simp [h] at hs'
  obtain ⟨r,hv',hr⟩ := exists_between hR
  obtain ⟨u,hu,hi⟩ := interior_bound (hv.trans hv') hr hC hL
  obtain ⟨b,hu',ht⟩ := rawTerm_bound (hv.trans hR).le hC hL ‖(U:ℂ)/2*l‖
  have h := closedBall_subset_closedBall (x := (0:ℂ)) hr.le
  rw [← rawIntegral_eq,← ray_eq]
  exact finitePart_sum_endpoint (f := payload s (l*c/2) w)
    (g := fun x => l^s * density s l c w (l*x)) (h := rawSum s l c w U)
    hs₀ h₀ hv hv' ((U:ℂ)/2*l) (fun j => (ha j).mono h)
    hu hu' (hi (f := payload s (l*c/2) w) hs ha hb) (fun j x hx => ht (f := payload s (l*c/2) w) (z := (U:ℂ)/2*l) le_rfl hb j x (h hx))
    (interior_series (hv.trans hv') hr he hW hs hl hw c) (fun x _ => rawSum_eq s l c w U x)


/-- `lem:angular`. The difference on the initial ray consists of
the summed endpoint terms. All constants are uniform on the given
sets of parameters, for every nonnegative U. -/
theorem angular_ray (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hW : 0 ≤ W) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 < M ∧ ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 →
      -1 < s.re → s.re < 0 → l ≠ 0 → ‖l*c/2‖ ≤ T →
      (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) → ∀ U : ℝ,
      ‖angularIntegral s l c w v U - ray s l c w v U‖ ≤
        M * Real.exp (-((U:ℂ)/2*l).re*v + M*Real.sqrt ‖(U:ℂ)/2*l‖) := by
  have hp : 0 < 1+Real.exp ε := by positivity
  obtain ⟨r,hr,h⟩ := exists_between ((lt_div_iff₀ hp).mpr he)
  have he' := (lt_div_iff₀ hp).mp h
  obtain ⟨C,L,hC,hL,hm⟩ := payload_bound (hv.trans hr) he' hW hT
  obtain ⟨M,hM,hb⟩ := endpoint_bound hv hr hC.le hL.le
  refine ⟨M,hM,?_⟩
  intro s l c w hs hs₀ hs' hl hX hw U
  obtain ⟨ha,hf⟩ := hm hs hX hw
  have hh := ray_sum hv hr he' hW hs hs₀ hs' hl hw hC.le hL.le U ha hf
  rw [norm_sub_rev,← hh.tsum_eq]
  exact (norm_tsum_le_tsum_norm hh.summable.norm).trans
    (hb s _ hs₀ hs' hs _ ha hf).2

end CLRT.Kummer
