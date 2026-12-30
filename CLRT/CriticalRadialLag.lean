module

public import CLRT.CriticalRadialOffset

/-! Polynomial gain from integration over the lag in the boundary term. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

private def lagKernel (p H ξ : ℝ) := ξ^(p-1) * Real.exp (-(H*ξ)/4)

private theorem lag_int (hp : 0 < p) {H : ℝ} (hH : 0 < H) :
    IntegrableOn (lagKernel p H) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < p-1 by linarith) (show (0:ℝ) < 1 by norm_num) (show 0 < H/4 by positivity)
  simp only [Real.rpow_one] at h
  exact h.congr_fun (fun x _ => by unfold lagKernel; ring_nf) measurableSet_Ioi

theorem critical_lag (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ D : ℝ, 0 < D → ∀ H : ℝ, 0 < H → ∀ B : ℝ, 0 ≤ B →
      ∀ f : ℝ → ℂ, (∀ ξ ∈ Ioc (0:ℝ) D, ‖f ξ‖ ≤ B*(ξ^(p-1) * Real.exp (-(H*ξ)/4))) →
        ‖∫ ξ in Ioc (0:ℝ) D, f ξ‖ ≤ B*(M/H^p) := by
  let M := ∫ ξ in Ioi (0:ℝ), lagKernel p 1 ξ
  refine ⟨|M|+1,by positivity,?_⟩
  intro D hD H hH B hB f hf
  have hi : IntegrableOn (lagKernel p H) (Ioc 0 D) := (lag_int hp hH).mono_set Ioc_subset_Ioi_self
  refine (norm_integral_le_of_norm_le (hi.const_mul B)
    ((ae_restrict_mem measurableSet_Ioc).mono hf)).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hB
  apply (le_div_iff₀ (by positivity : 0 < H^p)).mpr
  have he : (∫ ξ in Ioc (0:ℝ) D, lagKernel p H ξ) * H^p =
      ∫ y in Ioc (0:ℝ) (H*D), lagKernel p 1 y := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := D) (lagKernel p 1) hH.ne'
    rw [mul_zero,intervalIntegral.integral_of_le hD.le,
      intervalIntegral.integral_of_le (mul_pos hH hD).le,smul_eq_mul,← div_eq_inv_mul] at h
    rw [← (eq_div_iff hH.ne').mp h,← integral_mul_const,← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc (fun ξ hξ => ?_)
    unfold lagKernel
    rw [one_mul,Real.mul_rpow hH.le hξ.1.le, Real.rpow_sub_one hH.ne']
    field_simp
  rw [he]
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] lagKernel p 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have : 0 < y := hy
    change 0 ≤ lagKernel p 1 y
    unfold lagKernel
    positivity
  exact (setIntegral_mono_set (s := Ioc 0 (H*D)) (lag_int hp zero_lt_one) hn
    (ae_of_all _ fun x hx => hx.1)).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))

private theorem damp_lag {l : ℝ} (hq : 0 ≤ q) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ≤ 1-l) :
    Real.exp (l*q/2)*(1+(1+q)*(1-l)) ≤
      4*Real.exp (1/2)*Real.exp (q/2)*Real.exp (-((1+q)*ξ)/4) := by
  have h₀ : 0 ≤ (1+q)*(1-l) := mul_nonneg (by positivity) (sub_nonneg.mpr hl.2)
  have hb : 1+(1+q)*(1-l) ≤ 4 * Real.exp ((1+q)*(1-l)/4) := by
    linarith [Real.add_one_le_exp ((1+q)*(1-l)/4)]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (4:ℝ) (Real.exp (1/2)), mul_assoc,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hξ (by positivity :
    0 ≤ 1+q),hl.1])

theorem critical_slope (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) :
    ∃ K : ℝ, 0 < K ∧ ∀ q d t ξ : ℝ, 0 ≤ q → 0 ≤ d → t ≤ 1 → 0 ≤ ξ → ξ ≤ t →
      ‖boundarySlope ((t:ℂ)-ξ) q (knownCritical n α q) d 0‖ ≤
        K * (1+d)^3 * Real.exp (q/2) / (1+q) * Real.exp (-((1+q)*ξ)/4) := by
  obtain ⟨K,hK,h⟩ := critical_offset n hα ht
  refine ⟨K * (4*Real.exp (1/2)),by positivity,?_⟩
  intro q d t ξ hq hd ht hξ hξt
  let c := knownCritical n α q
  let l := t-ξ
  have hl : l ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hξt, by unfold l; linarith⟩
  have ho := h q d l hq hd hl
  have he : boundarySlope ((t:ℂ)-ξ) q c d 0 =
      ↑(Real.exp (l*q/2)*(l/2)*(d+(1+l*q)*(Y c q d-c))) := by
    rw [boundarySlope_zero]
    unfold l
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hl.1 zero_le_two))]
  have h₁ := mul_le_mul_of_nonneg_left (le_of_lt (by linarith [hl.2] : l/2 < 1))
    (Real.exp_pos (l*q/2)).le
  rw [mul_one] at h₁
  apply (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+q)]
  have h₂ := mul_le_mul_of_nonneg_left ho (Real.exp_pos (l*q/2)).le
  have h₃ := mul_le_mul_of_nonneg_left (damp_lag hq hl (by unfold l; linarith : ξ ≤ 1-l))
    (by positivity : 0 ≤ K*(1+d)^3)
  dsimp only [c] at *
  linarith

/-- `sec:rapid`. At zero angle a fixed lower bound on the lag exponent
suffices, provided its distance from the endpoint is less than one half. -/
theorem critical_lag_bound (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) (h : CriticalBranch U s)
    (hw : Solution U F s w 1 D ((n:ℝ)+1) ε) (hd : D ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, (t:ℂ) ∈ U → D ≤ t → t ≤ 1 → p ≤ t*((n:ℝ)+1)/2 →
      ∀ q d : ℝ, 0 ≤ q → 0 ≤ d →
      ‖W s w ((n:ℝ)+1) D t q (knownCritical n α q) d 0‖ ≤
        B * (1+d)^3 * (Real.exp (q/2) / (1+q)^(p+1)) := by
  obtain ⟨K,hK,hk⟩ := critical_slope n hα ht
  obtain ⟨M,hM,hm⟩ := critical_lag hp
  obtain ⟨J,hJ,hj⟩ := h.A_bound hw hv he
  refine ⟨K*M*J,by positivity,?_⟩
  intro t hu hD ht hp' q d hq hd'
  let B := J*(K*(1+d)^3*Real.exp (q/2)/(1+q))
  unfold W
  refine (hm D hd.1 (1+q) (by positivity) B (by unfold B; positivity) _ ?_).trans_eq ?_
  · intro ξ hξ
    have hξ' := Ioc_subset_Icc_self hξ
    have hA := (hj _ hu ξ hξ' 0 ⟨le_rfl,hv.le⟩).1
    have hP : p-1 ≤ (exponent ((n:ℝ)+1) t - 1).re := by
      simp [exponent,hp']
    have hb := Real.rpow_le_rpow_of_exponent_ge hξ.1 (hξ.2.trans hd.2.le) hP
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hξ.1]
    refine (mul_le_mul (mul_le_mul hb hA (norm_nonneg _) (Real.rpow_nonneg hξ.1.le _))
      (hk q d t ξ hq hd' ht hξ.1.le (hξ.2.trans hD)) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hξ.1.le _) hJ.le)).trans_eq ?_
    unfold B
    ring
  · rw [Real.rpow_add (by positivity : 0 < 1+q),Real.rpow_one]
    unfold B
    field_simp

end CLRT.ABC

