module

public import CLRT.VolterraEquation
public import CLRT.KummerReal
import CLRT.SingularityPositiveDef

/-!
# Reality of the weights at real scales
-/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Kummer Filter
open scoped ComplexConjugate
namespace CLRT.Volterra

variable {F : ℂ → ℂ} {d x r : ℝ}

private theorem real_integral {f : ℝ → ℂ} (hr : 0 ≤ r)
    (hf : ∀ t ∈ Icc 0 r, conj (f t) = f t) :
    conj (∫ t in (0:ℝ)..r, f t) = ∫ t in (0:ℝ)..r, f t := by
  rw [intervalIntegral.integral_of_le hr,← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => hf t (Ioc_subset_Icc_self ht))

private theorem real_conv (hF : ∀ y ∈ Icc (0:ℝ) d, (F y).im = 0) (j : ℕ)
    (hr : r ∈ Icc 0 d) : conj (conv F (j+1) r) = conv F (j+1) r := by
  induction j generalizing r with
  | zero =>
    rw [conv_one]
    exact Complex.conj_eq_iff_im.mpr (hF r hr)
  | succ j ih =>
    rw [conv_real]
    apply real_integral hr.1
    intro t ht
    rw [map_mul,ih ⟨ht.1,ht.2.trans hr.2⟩,
      Complex.conj_eq_iff_im.mpr (hF (r-t) ⟨sub_nonneg.mpr ht.2,
        (sub_le_self _ ht.1).trans hr.2⟩)]

private theorem real_M_param (s l c : ℝ) (m : ℕ) :
    (M ((s:ℂ)+m) ((l:ℂ)*c/2)).im = 0 := by
  simpa using real_M (s+m) (l*c/2)

theorem real_kernel (hF : ∀ y ∈ Icc (0:ℝ) d, (F y).im = 0) (s l c : ℝ)
    (m : ℕ) (hr : r ∈ Icc 0 d) :
    conj (kernel_M F s l c m r) = kernel_M F s l c m r := by
  unfold kernel_M kernel
  rw [Complex.conj_tsum]
  refine tsum_congr fun j => ?_
  rw [map_mul,real_conv hF j hr]
  have he : (taylorM s l c m (j+1)).im = 0 := by
    exact Singularity.coeff_real (F := fun z : ℂ => M ((s:ℂ)+m) (l*z/2))
      (analytic_M analyticAt_const ((analyticAt_const.mul analyticAt_id).div
        analyticAt_const two_ne_zero)) (Eventually.of_forall (fun y => real_M_param s l y m)) _
  rw [Complex.conj_eq_iff_im.mpr he]

theorem real_diag (s l c : ℝ) (m : ℕ) : conj (diag s l c m) = diag s l c m := by
  unfold diag
  split
  · exact map_one _
  · exact Complex.conj_eq_iff_im.mpr (real_M_param s l c m)

private theorem real_binom (s : ℝ) (m j : ℕ) : conj (binom s m j) = binom s m j := by
  have he (j : ℕ) : conj ((ascPochhammer ℂ j).eval ((s:ℂ)+m+1/2)) =
      (ascPochhammer ℂ j).eval ((s:ℂ)+m+1/2) := by
    induction j with
    | zero => simp
    | succ j ih => rw [ascPochhammer_succ_eval,map_mul,ih]; simp [map_ofNat]
  rw [binom,map_div₀,he,map_natCast]

private theorem conj_power {s : ℂ} (hs : conj s = s) (hr : 0 ≤ r) :
    conj ((r:ℂ)^s) = (r:ℂ)^s := by
  obtain ⟨u,rfl⟩ := Complex.conj_eq_iff_real.mp hs
  rw [← Complex.ofReal_cpow hr,Complex.conj_ofReal]

theorem real_transport {l : ℝ} (s : ℝ) (hl : 0 < l) (hr : 0 ≤ r) (m j : ℕ) :
    conj (transport s l r m j) = transport s l r m j := by
  rw [transport,map_mul,map_mul,real_binom]
  have he : (l:ℂ)/(l+r) = ↑(l/(l+r)) := by push_cast; rfl
  rw [he,conj_power (by simp) (by positivity)]
  simp

theorem real_row (hF : ∀ y ∈ Icc (0:ℝ) d, (F y).im = 0)
    (s L c : ℝ) (hL : d < L) (n m : ℕ) (hx : x ∈ Icc 0 d)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    conj (movingRows F s L c n m x t) = movingRows F s L c n m x t := by
  have hr : (1-t)*x ∈ Icc 0 d :=
    scaled_mem hx ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [movingRows,column,map_mul,map_neg,map_div₀,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,real_transport s (sub_pos.mpr (hx.2.trans_lt hL)) hr.1,
    real_kernel hF s _ c _ hr,real_diag]

private theorem real_term {g : ℝ → ℂ} (hF : ∀ y ∈ Icc (0:ℝ) d, (F y).im = 0)
    (s L c : ℝ) (hL : d < L) {ω : ℂ} (hw : ω.im = 0)
    (hg : ∀ y ∈ Icc (0:ℝ) d, (g y).im = 0)
    (j n : ℕ) (hx : x ∈ Icc 0 d) :
    conj (term (movingRows F s L c) ω g j n x) = term (movingRows F s L c) ω g j n x := by
  induction j generalizing n x with
  | zero =>
    by_cases hn : n = 0
    · simpa only [term,hn,ite_true] using Complex.conj_eq_iff_im.mpr (hg x hx)
    · simp [term,hn]
  | succ j ih =>
    by_cases hn : n = 0
    · simp [term,applyRows,hn]
    simp only [term,applyRows,ite_eq_right hn]
    rw [map_mul,Complex.conj_ofReal]
    congr 1
    apply real_integral zero_le_one
    intro t ht
    rw [map_mul,conj_power (by rw [map_sub,Complex.conj_eq_iff_im.mpr hw,map_one]) ht.1,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul,real_row hF s L c hL n m hx ht,ih m (scaled_mem hx ht)]

/-- `lem:flat`. At a real scale the recovered weights are real,
including at the endpoints of the time interval. -/
theorem weights_real {g : ℝ → ℂ} (hF : ∀ y ∈ Icc (0:ℝ) d, (F y).im = 0)
    (s L c : ℝ) (hL : d < L) {ω : ℂ} (hw : ω.im = 0)
    (hg : ∀ y ∈ Icc (0:ℝ) d, (g y).im = 0)
    (n : ℕ) (hx : x ∈ Icc 0 d) : (weights F s L c ω g n x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [weights,map_div₀,← Complex.ofReal_sub,real_diag,solve,Complex.conj_tsum]
  congr 1
  exact tsum_congr fun j => real_term hF s L c hL hw hg j n hx

end CLRT.Volterra
