module

public import CLRT.EigenRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complete weighted system and the second eigenvalue in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

theorem continuous_unique (hC : 0 < C) {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : Continuous h) (he : g =ᵐ[law C] h) : EqOn g h (Icc 0 C) := by
  intro x hx
  by_contra hne
  have hp : 0 < ∫ y in (0:ℝ)..C, (g y-h y)^2 :=
    intervalIntegral.integral_pos hC ((hg.sub hh).pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨x,hx,sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  rw [intervalIntegral.integral_of_le hC.le,← integral_Icc_eq_integral_Ioc] at hp
  apply hp.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [law_ae_iff.mp he] with y hy
  simp [hy]

theorem base_ne (hC : 0 < C) (a : ℝ) : base C a ≠ 0 := by
  intro h
  have he := base_ae C a
  rw [h] at he
  have hx := continuous_unique hC (mode_cont a) continuous_const
    (he.symm.trans (Lp.coeFn_zero ℝ _ _)) (left_mem_Icc.mpr hC.le)
  exact one_ne_zero ((mode_zero a).symm.trans hx)

theorem orthogonal (hC : 0 < C) (ha : Root C a) (hb : Root C b) (h : a ≠ b) :
    ⟪base C a,base C b⟫ = 0 := by
  have he : ⟪green C (base C a),base C b⟫ = ⟪base C a,green C (base C b)⟫ :=
    green_symmetric C _ _
  rw [root_eigen hC ha,root_eigen hC hb,real_inner_smul_left,real_inner_smul_right] at he
  exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero.mpr he] :
    (a⁻¹-b⁻¹) * ⟪base C a,base C b⟫ = 0)).resolve_left (sub_ne_zero.mpr (inv_injective.ne h))


def unit (C : ℝ) (a : {s : ℝ // Root C s}) := ‖base C a‖⁻¹ • base C a

theorem orthonormal (hC : 0 < C) : Orthonormal ℝ (unit C) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [unit,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (base_ne hC _))]
  · change ⟪unit C i,unit C j⟫ = 0
    rw [unit,unit,real_inner_smul_left,real_inner_smul_right,
      orthogonal hC i.2 j.2 (fun h => hij (Subtype.ext h)),mul_zero,mul_zero]

theorem complete (hC : 0 < C) (f : H C) (hf : ∀ i, ⟪f,unit C i⟫ = 0) : f = 0 := by
  refine base_total hC f fun a ha => ?_
  have ht := hf ⟨a,ha⟩
  rw [unit,real_inner_smul_right] at ht
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (base_ne hC _)))

theorem projection (hC : 0 < C) (ha : Root C a) (f : H C)
    (hf : ∀ b, Root C b → b ≠ a → ⟪f,base C b⟫ = 0) :
    f = (⟪f,base C a⟫ / ⟪base C a,base C a⟫) • base C a := by
  apply sub_eq_zero.mp
  apply base_total hC
  intro b hb
  rw [inner_sub_left,real_inner_smul_left]
  by_cases h : b = a
  · subst b
    rw [div_mul_cancel₀ _ (real_inner_self_pos.mpr (base_ne hC _)).ne',sub_self]
  · rw [hf b hb h,orthogonal hC ha hb (Ne.symm h),mul_zero,sub_zero]

theorem projection_continuous (hC : 0 < C) {g : ℝ → ℝ} (hg : Continuous g)
    {d : ℝ} (h : (mem_H C hg).toLp g = d • base C a) :
    EqOn g (fun x => d * mode a x) (Icc 0 C) := by
  apply continuous_unique hC hg (continuous_const.mul (mode_cont a))
  have he := (mem_H C hg).coeFn_toLp
  rw [h] at he
  filter_upwards [he,Lp.coeFn_smul d (base C a),base_ae C a] with x hx hh hm
  rw [← hx,hh,Pi.smul_apply,smul_eq_mul,hm]
  rfl


private theorem exists_other (hC : 0 < C) (ha : Root C a) : ∃ b, Root C b ∧ b ≠ a := by
  by_contra! h
  have hc : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  have he := projection hC ha ((mem_H C hc).toLp _)
    (fun b hb hn => (hn (h b hb)).elim)
  have ht := projection_continuous hC hc he (right_mem_Icc.mpr hC.le)
  simp only [ha.2,mul_zero] at ht
  exact one_ne_zero ht

def FirstTwo (C a b : ℝ) : Prop :=
  Root C a ∧ Root C b ∧ a < 1 ∧ 1 < b ∧ ∀ t, Root C t → t ≠ a → b ≤ t

/-- The two lowest Neumann–Dirichlet eigenvalues satisfy λ₁ < 1 < λ₂,
as required before selecting the growth exponent in `eq:scale-growth`. -/
theorem first_two (hC : 1 < C) : ∃ a b, FirstTwo C a b := by
  obtain ⟨a,⟨ha,hu⟩,_⟩ := principal_exists hC
  obtain ⟨L,hL,hg⟩ := root_gap hC ha hu
  let S := Ici L ∩ {b | mode b C = 0}
  have ht : Continuous (fun s => mode s C) :=
    Complex.continuous_re.comp ((Kummer.entire_s _).continuous.comp
      (Complex.continuous_ofReal.comp continuous_neg))
  have hs : IsClosed S := isClosed_Ici.inter (isClosed_eq ht continuous_const)
  obtain ⟨d,hd,hne⟩ := exists_other (zero_lt_one.trans hC) ha
  have he := hs.isLeast_csInf ⟨d,hg d hd hne,hd.2⟩ ⟨L,fun _ h => h.1⟩
  have hl : 1 < sInf S := hL.trans_le he.1.1
  exact ⟨a,sInf S,ha,⟨zero_lt_one.trans hl,he.1.2⟩,hu,hl,
    fun t h ht => he.2 ⟨hg t h ht,h.2⟩⟩

end CLRT.Eigen

