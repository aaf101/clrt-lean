module
public import CLRT.SmallShiftTaylorGrid
public import CLRT.SmallShiftTaylorDeriv
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix J.6. Taylor interpolation at small shifts. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace CLRT.Upper.SmallShift


variable {m : ℕ} {f : ℝ → ℝ} {H x : ℝ}

private theorem rescale (hm : 2 < m) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ y, |iteratedDeriv m f y| ≤ m.factorial * (2*Real.exp 1))
    (hB : ∀ y ∈ Icc (-2:ℝ) 2, |f y| ≤ H) (hx : x ∈ Icc (-1:ℝ) 1)
    {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (he : w^m = H)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |∑ i ∈ Finset.range m, t^i * (w^i * (iteratedDeriv i f x / (i.factorial:ℝ)))| ≤
      (1 + 2*Real.exp 1)*H := by
  have hwt : w*t ∈ Icc (0:ℝ) w :=
    ⟨mul_nonneg hw.1 ht.1,mul_le_of_le_one_right hw.1 ht.2⟩
  have hy : x+w*t ∈ Icc (-2:ℝ) 2 := by
    constructor <;> linarith only [hx.1,hx.2,hwt.1,hwt.2,hw.2]
  obtain ⟨z,_,hg⟩ := taylor_shift hf (by omega : 0 < m) x (w*t)
  have ha : |iteratedDeriv m f z * (w*t)^m / (m.factorial:ℝ)| ≤ 2*Real.exp 1 * H := by
    rw [abs_div,abs_mul,abs_pow,abs_of_nonneg hwt.1,Nat.abs_cast,
      div_le_iff₀ (by positivity)]
    have hp := mul_le_mul (hd z) (pow_le_pow_left₀ hwt.1 hwt.2 m)
      (pow_nonneg hwt.1 _) (by positivity)
    exact hp.trans_eq (by rw [he];ring)
  have hs (i : ℕ) : t^i * (w^i * (iteratedDeriv i f x / (i.factorial:ℝ))) =
      (w*t)^i * (iteratedDeriv i f x / (i.factorial:ℝ)) := by rw [mul_pow]; ring
  simp_rw [hs]
  rw [← sub_sub_cancel (f (x+w*t)) (∑ i ∈ Finset.range m, (w*t)^i * _),hg]
  exact (abs_sub _ _).trans ((add_le_add (hB _ hy) ha).trans_eq (by ring))

private theorem second_zero (hB : ∀ y ∈ Icc (-2:ℝ) 2, |f y| ≤ 0)
    (hx : x ∈ Icc (-1:ℝ) 1) : iteratedDeriv 2 f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [Icc_mem_nhds (by linarith [hx.1] : -2 < x)
      (by linarith [hx.2] : x < 2)] with y hy
    exact abs_nonpos_iff.mp (hB y hy)
  simpa using he.iteratedDeriv_eq 2

/-- The derivative interpolation estimate with the exponent 1−2/m.
The proof uses the rescaled Taylor polynomial on [x,x+H^(1/m)].
When H is zero, f vanishes in a neighborhood of the evaluation point. -/
theorem interpolation (m : ℕ) (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (H : ℝ), ContDiff ℝ ∞ f →
      (∀ y, |iteratedDeriv m f y| ≤ m.factorial * (2*Real.exp 1)) →
      H ∈ Icc (0:ℝ) 1 → (∀ y ∈ Icc (-2:ℝ) 2, |f y| ≤ H) →
      ∀ x ∈ Icc (-1:ℝ) 1, |iteratedDeriv 2 f x| ≤ C * H^((1:ℝ)-2/m) := by
  obtain ⟨K,hK,hp⟩ := polynomial_bound m hm
  refine ⟨2*K*(1+2*Real.exp 1),by positivity,?_⟩
  intro f H hf hd hH hB x hx
  rcases hH.1.eq_or_lt with h₀|h₀
  · subst H
    rw [second_zero hB hx,abs_zero]
    positivity
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  let w := H^((1:ℝ)/m)
  have he : w^m = H := by
    rw [show w = _ from rfl,← Real.rpow_mul_natCast h₀.le,
      div_mul_cancel₀ _ hmp.ne',Real.rpow_one]
  have hw : 0 < w := Real.rpow_pos_of_pos h₀ _
  have hu : w ≤ 1 := Real.rpow_le_one h₀.le hH.2 (by positivity)
  have ht := hp (fun i => w^i*(iteratedDeriv i f x / (i.factorial:ℝ))) _
    (show 0 ≤ (1+2*Real.exp 1)*H by positivity)
    (rescale hm hf hd hB hx ⟨hw.le,hu⟩ he)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,Nat.abs_cast,
    show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at ht
  have he' : H^((1:ℝ)-2/m) = H/w^2 := by
    rw [Real.rpow_sub h₀,Real.rpow_one,show w = _ from rfl,← Real.rpow_mul_natCast h₀.le]
    push_cast
    ring_nf
  rw [he',← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hw)]
  linarith only [ht]

/-- Integrating the second-derivative estimate twice when f has a
minimum of zero at the origin. This includes negative increments. -/
theorem quadratic (hf : ContDiff ℝ ∞ f) (hn : ∀ y, 0 ≤ f y)
    (hz : f 0 = 0) {B : ℝ} (hB : ∀ y ∈ Icc (-1:ℝ) 1, |iteratedDeriv 2 f y| ≤ B) :
    deriv f 0 = 0 ∧ ∀ a : ℝ, |a| ≤ 1 → f a ≤ (B/2) * a^2 := by
  have hl : IsLocalMin f 0 := Eventually.of_forall fun y => hz.trans_le (hn y)
  have hd : deriv f 0 = 0 := hl.hasDerivAt_eq_zero
    ((hf.differentiable (by simp)) 0).hasDerivAt
  refine ⟨hd,?_⟩
  intro a ha
  obtain ⟨y,hy,he⟩ := taylor_shift hf (m:=2) (by decide) 0 a
  rw [zero_add] at hy he
  have h : y ∈ Icc (-1:ℝ) 1 := by
    exact uIcc_subset_Icc (by norm_num) (abs_le.mp ha) hy
  have hval : f a = iteratedDeriv 2 f y * a^2 / 2 := by
    simpa [Finset.sum_range_succ,hz,iteratedDeriv_one,hd,Nat.factorial] using he
  rw [hval]
  linarith only [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB _ h)) (sq_nonneg a)]

end CLRT.Upper.SmallShift

