module

public import CLRT.GivenQCurvatureEvents
import all CLRT.Conditional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second moment test for gains conditional on q in `prop:conditional`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.GivenQ
open Real Conditional ProbabilityTheory

variable {k n m : ℕ} {u : Fin k → ℝ}



private def weight (m : Fin k → ℝ) (w : ℝ → ℝ) (p : Columns k) :=
  w (colSq p.2) * exp (colDot m p.2)


private def law (m : Fin k → ℝ) (w : ℝ → ℝ) :=
  (columnsLaw (0:Fin k → ℝ) 0).withDensity (fun p => ENNReal.ofReal (weight m w p))


private theorem law_integral (m : Fin k → ℝ) (w : ℝ → ℝ) (hw : Measurable w)
    (hp : ∀ q, 0 ≤ w q) (f : Columns k → ℝ) :
    (∫ p, f p ∂law m w) = ∫ p, f p * weight m w p ∂columnsLaw 0 0 := by
  have hm : Measurable (weight m w) := by unfold weight colDot colSq;fun_prop
  rw [law,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  have hn : 0 ≤ weight m w p := mul_nonneg (hp _) (exp_pos _).le
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul,mul_comm]


private theorem adjusted_exp (m : Fin k → ℝ) (w : ℝ → ℝ) (r : ℝ) (p : Columns k) :
    exp (r*colDot m p.1) * weight m w p =
    expPair (r • m) m p * w (colSq p.2) := by
  have he : colDot (r • m) p.1 = r*colDot m p.1 := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [weight,expPair,he,exp_add]
  ring


private theorem law_exp (m : Fin k → ℝ) (w : ℝ → ℝ) (hw : Measurable w)
    (hp : ∀ q, 0 ≤ w q) (hb : ∃ B, ∀ q, w q ≤ B) (r : ℝ) :
    Integrable (fun p => exp (r*colDot m p.1)) (law m w) := by
  have hm : Measurable (weight m w) := by unfold weight colDot colSq;fun_prop
  rw [law,integrable_withDensity_iff hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hn (p : Columns k) : 0 ≤ weight m w p := mul_nonneg (hp _) (exp_pos _).le
  simp_rw [ENNReal.toReal_ofReal (hn _),adjusted_exp]
  obtain ⟨B,hB⟩ := hb
  have hg : Measurable (fun p : Columns k => w (colSq p.2)) := by unfold colSq;fun_prop
  exact (pair_integrable _ _).mul_bdd (c:=B) hg.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (hp _)).trans_le (hB _))



private theorem law_ident (m : Fin k → ℝ) (w : ℝ → ℝ) (hw : Measurable w)
    (hp : ∀ q, 0 ≤ w q) (hb : ∃ B, ∀ q, w q ≤ B) (r : ℝ) (ψ : Test (Columns k)) :
    (∫ p, ψ.reject p * w (colSq p.2) ∂columnsLaw (r • m) m) =
      exp (-((colSq (r • m)+colSq m)/2)) *
      ∫ p, ψ.reject p * exp (r*colDot m p.1) ∂law m w := by
  obtain ⟨B,hB⟩ := hb
  have hB' : 0 < B+1 := by linarith only [hp 0,hB 0]
  let g := fun p : Columns k => ψ.reject p * w (colSq p.2) / (B+1)
  have hg : Measurable g :=
    (ψ.measurable.mul (hw.comp (by unfold colSq;fun_prop))).div_const _
  have hv (p : Columns k) : g p ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (ψ.bounds p).1 (hp _)) hB'.le,
     (div_le_one hB').mpr ((mul_le_of_le_one_left (hp _) (ψ.bounds p).2).trans
      ((hB _).trans (le_add_of_nonneg_right zero_le_one)))⟩
  have ht := pair_tilt (r • m) m ⟨g,hg,hv⟩
  have he (p : Columns k) : g p * expPair (r • m) m p =
      ((ψ.reject p * exp (r*colDot m p.1)) * weight m w p)/(B+1) := by
    rw [mul_assoc (ψ.reject p) _ (weight _ _ _),adjusted_exp]
    unfold g
    ring
  simp only [he] at ht
  unfold g at ht
  rw [integral_div,integral_div,←mul_div_assoc,div_left_inj₀ hB'.ne'] at ht
  rw [law_integral m w hw hp]
  exact ht


private theorem law_equal {α : ℝ} (ψ φ : Test (Columns k))
    (hψ : CondSimilar α ψ) (hφ : CondSimilar α φ) (m : Fin k → ℝ)
    (w : ℝ → ℝ) (hw : Measurable w) (hp : ∀ q, 0 ≤ w q) (hb : ∃ B, ∀ q, w q ≤ B) :
    (∫ p, ψ.reject p ∂law m w) = ∫ p, φ.reject p ∂law m w := by
  have hi : Integrable (weight m w) (columnsLaw 0 0) := by
    have h := law_exp m w hw hp hb 0
    have hm : Measurable (weight m w) := by unfold weight colDot colSq;fun_prop
    have hn (p : Columns k) : 0 ≤ weight m w p := mul_nonneg (hp _) (exp_pos _).le
    rw [law,integrable_withDensity_iff hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
    simpa only [zero_mul, exp_zero,one_mul,ENNReal.toReal_ofReal (hn _)] using h
  rw [law_integral m w hw hp,law_integral m w hw hp]
  unfold columnsLaw at hi ⊢
  rw [integral_prod_symm _ (ψ.mul_integrable hi),integral_prod_symm _ (φ.mul_integrable hi)]
  apply integral_congr_ae
  filter_upwards [hψ 0,hφ 0] with t ht hv
  simp only [weight,integral_mul_const]
  exact congrArg (· * _) (ht.trans hv.symm)

/- Proposition 1, conditioning on q. Nonnegative weighted gain on a
punctured interval forces a nonnegative second moment along the fixed
mean m of the second column. Conditional similarity removes the constant. -/

theorem curvature (ψ φ : Test (Columns k)) {α : ℝ} (hψ : CondSimilar α ψ)
    (hφ : CondSimilar α φ) (m : Fin k → ℝ) (w : ℝ → ℝ) (hw : Measurable w)
    (hp : ∀ q, 0 ≤ w q) (hb : ∃ B : ℝ, ∀ q, w q ≤ B)
    (h : ∀ᶠ r : ℝ in 𝓝[≠] 0,
      0 ≤ ∫ p, (ψ.reject p - φ.reject p) * w (colSq p.2) ∂((gaussian (r • m)).prod (gaussian m))) :
    0 ≤ ∫ p, (ψ.reject p - φ.reject p) * w (colSq p.2) *
      (Real.exp (colDot m p.2) * colDot m p.1 ^ 2) ∂((gaussian 0).prod (gaussian 0)) := by
  let X (p : Columns k) := colDot m p.1
  have he : ∀ r : ℝ, Integrable (fun p => exp (r * X p)) (law m w) := law_exp m w hw hp hb
  have hs := law_equal ψ φ hψ hφ m w hw hp hb
  have hm : ∀ᶠ r in 𝓝[≠] (0:ℝ), axialPower (law m w) X φ.reject r ≤
      axialPower (law m w) X ψ.reject r := by
    filter_upwards [h] with r hr
    change 0 ≤ ∫ p, (ψ.reject p - φ.reject p) * w (colSq p.2) ∂columnsLaw (r • m) m at hr
    simp_rw [sub_mul] at hr
    rw [integral_sub (weight_int ψ _ w hw hp hb) (weight_int φ _ w hw hp hb),sub_nonneg,
      law_ident m w hw hp hb r, law_ident m w hw hp hb r] at hr
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ (exp_pos _)).mp hr) (exp_pos _).le
  have hv := (local_moments (ψ:=ψ.reject) (φ:=φ.reject) ⟨ψ.measurable,ψ.bounds⟩
    ⟨φ.measurable,φ.bounds⟩ he hs.le hm).2
  have hi := integrable_pow_of_mem_interior_integrableExpSet
    (show 0 ∈ interior (integrableExpSet X (law m w)) from by
      rw [show integrableExpSet X (law m w) = univ from eq_univ_of_forall he,interior_univ]
      trivial) 2
  rw [← sub_nonneg, ←integral_sub (ψ.mul_integrable hi) (φ.mul_integrable hi),
    law_integral m w hw hp] at hv
  refine hv.trans_eq (integral_congr_ae (ae_of_all _ fun p => ?_))
  unfold weight X
  ring

end CLRT.GivenQ

