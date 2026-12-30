module

public import CLRT.SectorContourPrimitive
public import CLRT.SectorRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Complex Set
namespace CLRT.Sector.Contour

def axisX (p : ℂ) (t : ℝ) : ℂ := p*t
def axisY (p : ℂ) (t : ℝ) : ℂ := Complex.sqrt (1-(axisX p t)^2)

variable {p : ℂ} {t : ℝ}

theorem conic (p : ℂ) (t : ℝ) : (axisX p t)^2 + (axisY p t)^2 = 1 := by
  rw [axisY, sqrt_sq,add_sub_cancel]

theorem deriv_axisX (p : ℂ) (t : ℝ) : HasDerivAt (axisX p) p t := by
  have h := ((hasDerivAt_id' t).ofReal_comp).const_mul p
  rw [ofReal_one,mul_one] at h
  exact h

private theorem bound (hp : ‖p‖ = 1) (ht : 0 ≤ t) :
    ((axisX p t)^2).re ≤ t^2 :=
  (Complex.re_le_norm _).trans_eq (by
    rw [norm_pow,axisX,norm_mul,hp,one_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht])

theorem diff_axisY (hp : ‖p‖ = 1) (ht : t ∈ Ico (0:ℝ) 1) :
    DifferentiableAt ℝ (axisY p) t ∧ 0 < (axisY p t).re := by
  have hr : 0 < (1-(axisX p t)^2).re := by
    rw [sub_re,one_re]
    nlinarith [bound hp ht.1, ht.1, ht.2]
  exact ⟨((Complex.hasDerivAt_sqrt (mem_slitPlane_iff.mpr (.inl hr))).comp t
    (((deriv_axisX p t).pow 2).const_sub 1)).differentiableAt,sqrt_right hr⟩

private theorem cont_axisY (hp : ‖p‖ = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousAt (axisY p) t := by
  have hr : 0 ≤ (1-(axisX p t)^2).re := by
    rw [sub_re,one_re]
    nlinarith [bound hp ht.1,ht.1,ht.2]
  exact (Complex.continuousAt_sqrt (.inl hr)).comp (f := fun t => 1-(axisX p t)^2)
    (((deriv_axisX p t).pow 2).const_sub 1).continuousAt


private theorem axis_slit (hi : p.im ≤ 0) (ht : 0 ≤ t) :
    axisY p t + I*axisX p t ∈ slitPlane := by
  apply chart_slit (conic p t)
  · simpa [axisX] using mul_nonpos_of_nonpos_of_nonneg hi ht
  · rw [axisY,Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _

private theorem reverse_slit (hp : ‖p‖ = 1) (hr : 0 ≤ p.re) (hi : 0 ≤ p.im)
    (ht : t ∈ Ico (0:ℝ) 1) : axisX p t + I*axisY p t ∈ slitPlane := by
  have hx : 0 ≤ (axisX p t).re := by simpa [axisX] using mul_nonneg hr ht.1
  have hy : 0 ≤ (axisX p t).im := by simpa [axisX] using mul_nonneg hi ht.1
  apply chart_slit (by rw [add_comm,conic]) _ hx
  have h := congrArg Complex.im (conic p t)
  rw [add_im, sq, sq,mul_im,mul_im,one_im] at h
  exact nonpos_of_mul_nonpos_right (by nlinarith [mul_nonneg hx hy]) (diff_axisY hp ht).2

variable {n : ℕ} {g : ℂ → ℂ} {z w : ℂ} {P : ℂ → ℂ}

theorem Primitive.cont {X Y : ℝ → ℂ} (hp : Primitive n g z w P) (hx : ContinuousAt X t)
    (hy : ContinuousAt Y t) (hs : Y t + I*X t ∈ slitPlane) :
    ContinuousAt (fun u => P (angle (X u) (Y u))) t := by
  have h₁ := (Complex.hasDerivAt_log hs).continuousAt.comp
    (f := fun v => Y v + I * X v) (hy.add (hx.const_mul I))
  exact (hp _).continuousAt.comp (f := fun v => angle (X v) (Y v)) h₁


private theorem arc_int (hg : Differentiable ℂ g) (hP : Primitive n g z w P)
    (hp : ‖p‖ = 1) (hi : p.im ≤ 0) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..b, p * (cexp (-(z^2)*(p*t)^2/2) *
      (Complex.sqrt (1-(p*t)^2))^(n+1) * g (w^2*(1-(p*t)^2)))) =
    P (angle (axisX p b) (axisY p b)) - P (angle 0 1) := by
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) :
      ContinuousAt (axisY p) t := cont_axisY hp ⟨ht.1,ht.2.trans hb.2⟩
  let f (v : ℝ) := P (angle (axisX p v) (axisY p v))
  have hf : f 0 = P (angle 0 1) := by simp [f,axisY,axisX]
  rw [← hf]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := f) hb.1
  · exact fun t ht => (hP.cont (deriv_axisX p t).continuousAt (h₁ _ ht)
      (axis_slit hi ht.1)).continuousWithinAt
  · intro t ht
    obtain ⟨hd,hr⟩ := diff_axisY hp (t := t) ⟨ht.1.le,ht.2.trans_le hb.2⟩
    have hne : axisY p t ≠ 0 := fun h => by rw [h,zero_re] at hr; exact lt_irrefl _ hr
    let h := hP.derivX (conic p) (axis_slit hi ht.1.le) (deriv_axisX p t) hd hne
    have he : weight n g z w (axisX p t) (axisY p t) * (p/axisY p t) =
        p * (cexp (-(z^2)*(axisX p t)^2/2) *
          (axisY p t)^(n+1) * g (w^2*(1-(axisX p t)^2))) := by
      have hu : (axisY p t)^2 = 1 - (axisX p t)^2 := sqrt_sq _
      rw [weight,hu,pow_succ _ (n+1)]
      field_simp
    rw [he] at h
    exact h
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.1]
    intro t ht
    have hy : ContinuousAt (fun v : ℝ => Complex.sqrt (1-(p*v)^2)) t := h₁ _ ht
    apply ContinuousAt.continuousWithinAt
    exact (((by fun_prop : ContinuousAt (fun v : ℝ => cexp (-(z^2)*(p*v)^2/2)) t).mul
      (hy.pow _)).mul (hg.continuous.continuousAt.comp
        (f := fun v : ℝ => w^2*(1-(p*v)^2)) (by fun_prop))).const_mul _

theorem first_edge (hg : Differentiable ℂ g) (hP : Primitive n g z w P)
    (hp : ‖p‖ = 1) (hi : p.im ≤ 0) :
    firstEdge n g z w p =
      P (angle (axisX p (1/2)) (axisY p (1/2))) - P (angle 0 1) :=
  arc_int hg hP hp hi (by constructor <;> norm_num)


open scoped ComplexOrder in
theorem real_edge (hg : Differentiable ℂ g) (hP : Primitive n g z w P) :
    (∫ t in (0:ℝ)..1, cexp (-(z^2)*(t:ℂ)^2/2) *
      (↑(Real.sqrt (1-t^2)) : ℂ)^(n+1) * g (w^2*(1-(t:ℂ)^2))) =
    P (angle 1 0) - P (angle 0 1) := by
  have h := arc_int (p := 1) (b := 1) hg hP norm_one (by simp) ⟨zero_le_one,le_rfl⟩
  simp only [axisY,axisX,ofReal_one,one_mul,one_pow,sub_self,sqrt_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hnn : 0 ≤ 1 - t^2 := by nlinarith [ht.1,ht.2]
  have he : Complex.sqrt (1-(t:ℂ)^2) = ↑(Real.sqrt (1-t^2)) := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub,
      Complex.sqrt_of_nonneg (by exact_mod_cast hnn),ofReal_re]
  simp only [he]

theorem last_edge (hg : Differentiable ℂ g) (hP : Primitive n g z w P)
    (hp : ‖p‖ = 1) (hr : 0 ≤ p.re) (hi : 0 ≤ p.im) :
    lastEdge n g z w p =
      P (angle 1 0) - P (angle (axisY p (1/2)) (axisX p (1/2))) := by
  have h₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : t ∈ Ico (0:ℝ) 1 :=
    ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : axisY p t ≠ 0 := by
    have h := (diff_axisY hp (h₀ t ht)).2
    intro he
    rw [he,zero_re] at h
    exact lt_irrefl _ h
  let f (v : ℝ) := -P (angle (axisY p v) (axisX p v))
  have hf : f 0 = -P (angle 1 0) := by simp [f,axisY,axisX]
  rw [lastEdge,show P (angle 1 0) - P (angle (axisY p (1/2)) (axisX p (1/2))) =
      f (1/2) - f 0 by rw [hf]; unfold f; ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := f) (by norm_num)
  · exact fun t ht => (hP.cont ((diff_axisY hp (h₀ t ht)).1.continuousAt)
      (deriv_axisX p t).continuousAt (reverse_slit hp hr hi (h₀ t ht))).neg.continuousWithinAt
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h := (hP.derivY (X := axisY p) (Y := axisX p) (fun u => by rw [add_comm,conic])
      (reverse_slit hp hr hi (h₀ t ht')) (diff_axisY hp (h₀ t ht')).1
      (deriv_axisX p t) (h₁ t ht')).neg
    have he : -(weight n g z w (axisY p t) (axisX p t) * (-p/axisY p t)) =
        p * (cexp (-(z^2)*(1-(axisX p t)^2)/2) *
          (axisX p t)^(n+2) * g (w^2*(axisX p t)^2) / axisY p t) := by
      have hu : (axisY p t)^2 = 1 - (axisX p t)^2 := sqrt_sq _
      rw [weight,hu]
      ring
    rw [he] at h
    exact h
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    intro t ht
    have hy : ContinuousAt (fun v : ℝ => Complex.sqrt (1-(p*v)^2)) t :=
      (diff_axisY hp (h₀ t ht)).1.continuousAt
    apply ContinuousAt.continuousWithinAt
    have hg' : Continuous g := hg.continuous
    exact ((by fun_prop : ContinuousAt (fun v : ℝ => cexp (-(z^2)*(1-(p*v)^2)/2) *
      (p*v)^(n+2) * g (w^2*(p*v)^2)) t).div hy (h₁ t ht)).const_mul _

end CLRT.Sector.Contour
