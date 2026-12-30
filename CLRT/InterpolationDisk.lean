module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interpolation from a real interval to a complex disk

Appendix C.1, `eq:interp`. The reciprocal map takes the inner circle
to the smallness interval. The maximum principle on the full annulus
applied to powers of f gives the three-circles bound at radius 16.
Taking arbitrarily high powers removes the integer rounding factor.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace CLRT
namespace InterpolationDisk

private def slit (η : ℝ) (z : ℂ) : ℂ :=
  (η : ℂ) / 4 * (6 + (z + z⁻¹))

private theorem inner {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Icc η (2 * η), slit η z = t := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)
  refine ⟨η / 4 * (6 + 2 * z.re), ?_, ?_⟩
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hr.1 hη.le,
      mul_le_mul_of_nonneg_left hr.2 hη.le]
  · unfold slit
    rw [Complex.inv_eq_conj hz, Complex.add_conj]
    push_cast
    ring

private theorem reciprocal (y : ℂ) : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ z + z⁻¹ = y := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (y^2-4) zero_lt_two
  let a := (y+d)/2
  let b := (y-d)/2
  have ha : a+b = y := by unfold a b; ring
  have hb : a*b = 1 := by
    calc
      _ = (y^2-d^2)/4 := by unfold a b; ring
      _ = 1 := by rw [hd]; ring
  by_cases h : 1 ≤ ‖a‖
  · exact ⟨a,h,by rwa [inv_eq_of_mul_eq_one_right hb]⟩
  have h' : 1 ≤ ‖b‖ := by
    have hprod := congrArg norm hb
    rw [norm_mul,norm_one] at hprod
    by_contra! hb'
    exact ((mul_le_of_le_one_right (norm_nonneg a) hb'.le).trans_lt (not_le.mp h)).ne hprod
  exact ⟨b,h',by rwa [inv_eq_of_mul_eq_one_right ((mul_comm b a).trans hb), add_comm]⟩

private theorem preimage {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : ‖w‖ ≤ η) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 16 ∧ slit η z = w := by
  have ht : ‖4*w / (η:ℂ) - 6‖ ≤ 10 := by
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hη.le,
      Complex.norm_ofNat,Complex.norm_ofNat]
    have : 4 * ‖w‖ / η ≤ 4 := (div_le_iff₀ hη).mpr (by linarith)
    linarith
  obtain ⟨z,hz,he⟩ := reciprocal (4*w / (η:ℂ) - 6)
  refine ⟨z,hz,?_,?_⟩
  · rw [← he] at ht
    have hi : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz
    have h := norm_sub_le (z+z⁻¹) z⁻¹
    rw [add_sub_cancel_right] at h
    linarith
  · have hn : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    rw [slit,he]
    field_simp
    ring

private def region : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 512}

private theorem nonzero {z : ℂ} (hz : z ∈ region) : z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hz.1)

private theorem image {η : ℝ} (hη : 0 < η) :
    MapsTo (slit η) region (closedBall 0 (200 * η)) := by
  intro z hz
  have hi : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz.1
  have ht : ‖(6 : ℂ) + (z + z⁻¹)‖ ≤ 519 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith [norm_add_le z z⁻¹,hz.2]
  rw [mem_closedBall, dist_zero_right, slit, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hη.le,Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left ht hη.le]

private theorem closed : IsClosed region :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private theorem boundary {z : ℂ} (hz : z ∈ frontier region) :
    ‖z‖ = 1 ∨ ‖z‖ = 512 := by
  have h : z ∈ region := closed.closure_eq ▸ frontier_subset_closure hz
  by_contra! hn
  have ho : IsOpen {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < 512} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hs : {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < 512} ⊆ region := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  exact hz.2 (interior_maximal hs ho ⟨lt_of_le_of_ne h.1 hn.1.symm, lt_of_le_of_ne h.2 hn.2⟩)

private theorem slit_diff (η : ℝ) : DifferentiableOn ℂ (slit η) region := by
  have hi : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) region :=
    differentiableOn_id.inv (fun _ hz => nonzero hz)
  exact (differentiableOn_const _).mul
    ((differentiableOn_const _).add (differentiableOn_id.add hi))

private theorem annular {η m : ℝ} (hη : 0 < η) (hm : 0 ≤ m) (f : ℂ → ℂ) (n : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall 0 (200 * η)))
    (hsmall : ∀ t ∈ Icc η (2 * η), ‖f t‖ ≤ m)
    (hbig : ∀ w ∈ closedBall (0 : ℂ) (200 * η), ‖f w‖ ≤ m * 512 ^ n)
    (w : ℂ) (hw : ‖w‖ ≤ η) :
    ‖f w‖ ≤ m * 16 ^ n := by
  let H (z : ℂ) := f (slit η z) / z ^ n
  have hb : Bornology.IsBounded region := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 512)).subset ?_
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact hz.2
  have hd' : DiffContOnCl ℂ H region := by
    apply DifferentiableOn.diffContOnCl
    rw [closed.closure_eq]
    exact (hd.comp (slit_diff η) (image hη)).div (differentiableOn_id.pow n)
      (fun _ hz => pow_ne_zero _ (nonzero hz))
  have hf (z : ℂ) (hz : z ∈ frontier region) : ‖H z‖ ≤ m := by
    unfold H
    rw [norm_div, norm_pow]
    rcases boundary hz with hi | ho
    · obtain ⟨t, ht, hzt⟩ := inner hη hi
      rw [hi, one_pow, div_one, hzt]
      exact hsmall t ht
    · have hr : z ∈ region := closed.closure_eq ▸ frontier_subset_closure hz
      rw [ho, div_le_iff₀ (by positivity)]
      exact hbig _ (image hη hr)
  obtain ⟨z,hz,hu,he⟩ := preimage hη hw
  have hr : z ∈ region := ⟨hz,hu.trans (by norm_num)⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd' hf (subset_closure hr)
  unfold H at h
  rw [norm_div,norm_pow,he, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hz) n)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) hm)

private theorem rounded {η m M : ℝ} (hη : 0 < η) (hm : 0 < m) (hmM : m ≤ M)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 (200*η)))
    (hsmall : ∀ t ∈ Icc η (2*η), ‖f t‖ ≤ m)
    (hbig : ∀ w ∈ closedBall (0:ℂ) (200*η), ‖f w‖ ≤ M)
    (w : ℂ) (hw : ‖w‖ ≤ η) : ‖f w‖ ^ 9 ≤ 512^4*(m^5*M^4) := by
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near ((one_le_div hm).mpr hmM)
    (by norm_num : (1 : ℝ) < 512)
  have h₁ := (div_lt_iff₀' hm).mp hhi
  have h₂ := (le_div_iff₀' hm).mp hlo
  have h := annular hη hm.le f (n+1) hd hsmall (fun z hz => (hbig z hz).trans h₁.le) w hw
  have hp : (16^(n+1):ℝ)^9 = (512 * 512^n)^4 := by
    rw [← pow_mul, Nat.mul_comm,pow_mul,show (16:ℝ)^9 = 512^4 by norm_num,
      ← pow_mul, Nat.mul_comm, pow_mul, pow_succ' (512:ℝ)]
  calc
    _ ≤ (m * 16^(n+1))^9 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ = 512^4*(m^5*(m*512^n)^4) := by rw [mul_pow,hp]; ring
    _ ≤ _ := by gcongr

end InterpolationDisk

/-- Appendix C.1, `eq:interp`. The full-disk three-circles estimate
with exponents 5/9 and 4/9, stated after taking ninth powers. -/
theorem disk_interp {η m M : ℝ} (hη : 0 < η) (hm : 0 < m) (hmM : m ≤ M)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 (200*η)))
    (hsmall : ∀ t ∈ Icc η (2*η), ‖f t‖ ≤ m)
    (hbig : ∀ w ∈ closedBall (0:ℂ) (200*η), ‖f w‖ ≤ M)
    (w : ℂ) (hw : ‖w‖ ≤ η) : ‖f w‖ ^ 9 ≤ m^5*M^4 := by
  have hM := hm.trans_le hmM
  by_contra! h
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (512^4 : ℝ) ((one_lt_div (by positivity)).mpr h)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hp
  have h₁ (t : ℝ) (ht : t ∈ Icc η (2*η)) : ‖f t ^ p‖ ≤ m^p := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht) p
  have h₂ (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (200*η)) : ‖f z ^ p‖ ≤ M^p := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbig z hz) p
  have hb := InterpolationDisk.rounded hη (pow_pos hm p)
    (pow_le_pow_left₀ hm.le hmM p) (fun z => f z ^ p) (hd.pow p) h₁ h₂ w hw
  rw [norm_pow,← pow_mul, Nat.mul_comm p 9,pow_mul,
    ← pow_mul m, Nat.mul_comm p 5, pow_mul m,
    ← pow_mul M, Nat.mul_comm p 4, pow_mul M, ← mul_pow] at hb
  exact hp.not_ge hb

/-- Reflected interval version of `eq:interp`, obtained by negating the input. -/
theorem disk_interp_neg {η m M : ℝ} (hη : 0 < η) (hm : 0 < m) (hmM : m ≤ M)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 (200*η)))
    (hsmall : ∀ t ∈ Icc η (2*η), ‖f (-t)‖ ≤ m)
    (hbig : ∀ w ∈ closedBall (0:ℂ) (200*η), ‖f w‖ ≤ M)
    (w : ℂ) (hw : ‖w‖ ≤ η) : ‖f w‖ ^ 9 ≤ m^5*M^4 := by
  have hn : MapsTo Neg.neg (closedBall (0:ℂ) (200*η)) (closedBall 0 (200*η)) := by
    intro z hz
    simpa [mem_closedBall] using hz
  have h := disk_interp hη hm hmM (fun z => f (-z)) (hd.comp (differentiableOn_neg _) hn)
    (fun t ht => by simpa using hsmall t ht)
    (fun z hz => hbig _ (hn hz)) (-w) (by simpa)
  simpa using h

end CLRT
