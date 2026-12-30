module

public import CLRT.Shift
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Conditional comparison in original column coordinates

For `prop:conditional`, rotate the first coordinate to the direction
of the fixed nonzero T. Both the decision and its probability under
a shifted Gaussian are transported by this rotation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set WithLp

namespace CLRT.FixedT
open CLRT.Conditional (gaussian gaussian_ac Valid rule quadratic gaussian_local_loss)

variable {n : ℕ}
local notation "V" => (Fin (n + 1) → ℝ)

/-- The fixed-t CLRT in `prop:conditional`, as the exact likelihood
comparison at the given scalar cutoff c. -/
def decision (t : V) (c : ℝ) (s : V) : ℝ :=
  if c < lrStatistic (colSq s) (colSq t) (colDot s t) then 1 else 0

/-- At fixed t this is the section of the common CLRT of `sec:clrt`. -/
theorem decision_eq {c : ℝ → ℝ} (hc : Measurable c) (t s : V) :
    decision t (c (colSq t)) s = (asTest (clrt c hc) (n + 1)).reject (s, t) :=
  (clrt_reject hc s t).symm

private theorem meas_decision (t : V) (c : ℝ) : Measurable (decision t c) := by
  have hm : Measurable (fun s : V => lrStatistic (colSq s) (colSq t) (colDot s t)) := by
    unfold lrStatistic gramPlus colSq colDot
    fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const

private def coeff (n : ℕ) (q c : ℝ) (i : Fin (n + 1)) : ℝ :=
  if i = 0 then 1 else c / (q + c)

private theorem quad_coeff (x : V) (q c : ℝ) :
    quadratic (coeff n q c) Function.eval x =
      x 0 ^ 2 + c / (q + c) * (colSq x - x 0 ^ 2) := by
  unfold quadratic colSq
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => x i ^ 2)]
  simp only [Function.eval, coeff, Fin.succ_ne_zero, ↓reduceIte, one_mul,
    add_sub_cancel_left, Finset.mul_sum]

private theorem aligned_decision (t x : V) (c : ℝ) (hc : 0 < c) :
    decision (aligned 0 (colSq t)) c x =
      rule (coeff n (colSq t) c) Function.eval c x := by
  have hq : 0 ≤ colSq t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hd : colDot x (aligned 0 (colSq t)) = x 0 * Real.sqrt (colSq t) := by
    simp [colDot, aligned, mul_ite]
  have he : lrStatistic (colSq x) (colSq t) (x 0 * Real.sqrt (colSq t)) ≤ c ↔
      x 0 ^ 2 + c / (colSq t + c) * (colSq x - x 0 ^ 2) ≤ c := by
    rw [lr_le_iff_det _ _ _ _ hc, mul_pow, Real.sq_sqrt hq, add_comm (x 0 ^ 2),
      ← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_nonneg_of_pos hq hc)]
    constructor <;> intro h <;> linarith only [h]
  unfold decision rule
  rw [aligned_sq, hd, quad_coeff]
  exact if_congr (not_le.symm.trans ((not_congr he).trans not_le)) rfl rfl

local notation "O" => (Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1))

private theorem rotate_sq (H : O) (s : V) : colSq (rotate H s) = colSq s := by
  simpa [colSq, colDot, sq] using rotate_dot H s s

private theorem rotated_decision (H : O) (s t : V) (c : ℝ) :
    decision (rotate H t) c (rotate H s) = decision t c s := by
  rw [decision, rotate_sq, rotate_sq, rotate_dot, decision]

private theorem rotate_integral (H : O) {f : V → ℝ} (hf : Measurable f) (m : V) :
    (∫ x, f (rotate H x) ∂gaussian m) = ∫ x, f x ∂gaussian (rotate H m) := by
  rw [← integral_map_of_stronglyMeasurable (rotate_measurable H) hf.stronglyMeasurable,
    rotate_shift]

private theorem rotate_integral_null (H : O) {f : V → ℝ} (hf : Measurable f) :
    (∫ x, f (rotate H x) ∂gaussian 0) = ∫ x, f x ∂gaussian 0 := by
  rw [← integral_map_of_stronglyMeasurable (rotate_measurable H) hf.stronglyMeasurable,
    rotate_gaussian]

private theorem recover_ae (H : O) {f g : V → ℝ}
    (h : (fun x => f (rotate H x)) =ᵐ[gaussian 0] (fun x => g (rotate H x))) :
    f =ᵐ[gaussian 0] g := by
  have hi : MeasurePreserving (rotate H.symm) (gaussian 0) (gaussian 0) :=
    ⟨rotate_measurable H.symm, rotate_gaussian H.symm⟩
  have he (x : V) : rotate H (rotate H.symm x) = x := by
    unfold rotate
    rw [toLp_ofLp, H.apply_symm_apply, ofLp_toLp]
  filter_upwards [hi.quasiMeasurePreserving.ae h] with x hx
  change f (rotate H (rotate H.symm x)) = g (rotate H (rotate H.symm x)) at hx
  rwa [he] at hx

/-- Local loss in `prop:conditional` for an arbitrary fixed column t.
Any randomized rule with weakly smaller conditional size and non-null
disagreement has lower power at a nonzero mean of norm less than η.
The proof also covers t = 0 at a positive fixed cutoff. -/
theorem local_loss (t : V) {c : ℝ} (hc : 0 < c) (ψ : Test V)
    (hs : (∫ x, ψ.reject x ∂gaussian 0) ≤ ∫ x, decision t c x ∂gaussian 0)
    (hd : ¬ ψ.reject =ᵐ[gaussian 0] decision t c) {η : ℝ} (hη : 0 < η) :
    ∃ m : V, m ≠ 0 ∧ colSq m < η ^ 2 ∧
      (∫ x, ψ.reject x ∂gaussian m) < ∫ x, decision t c x ∂gaussian m := by
  obtain ⟨H, hH⟩ := rotate_exists (aligned 0 (colSq t)) t (aligned_sq 0 t)
  let w := coeff n (colSq t) c
  have hq : 0 ≤ colSq t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hw (i : Fin (n + 1)) : 0 ≤ w i := by
    unfold w coeff
    split
    · exact zero_le_one
    · exact (div_pos hc (add_pos_of_nonneg_of_pos hq hc)).le
  have he : rule w Function.eval c = fun x => decision t c (rotate H x) := by
    funext x
    have h := rotated_decision H x (aligned 0 (colSq t)) c
    rw [hH, aligned_decision t x c hc] at h
    exact h.symm
  let f := fun x => ψ.reject (rotate H x)
  have hv : Valid f := ⟨ψ.measurable.comp (rotate_measurable H), fun x => ψ.bounds _⟩
  have hsize : (∫ x, f x ∂gaussian 0) ≤ ∫ x, rule w Function.eval c x ∂gaussian 0 := by
    unfold f
    rw [he, rotate_integral_null H ψ.measurable, rotate_integral_null H (meas_decision t c)]
    exact hs
  have hne : ¬ f =ᵐ[gaussian 0] rule w Function.eval c := by
    rw [he]
    exact fun hh => hd (recover_ae H hh)
  obtain ⟨i, s, hn, hl, hpow⟩ :=
    gaussian_local_loss w hw (by simp [w, coeff]) c hv hsize hne hη
  let m : V := Pi.single i s
  have hnorm : colSq (rotate H m) = s ^ 2 := by
    rw [rotate_sq]
    simp [m, colSq, Pi.single_apply, ite_pow]
  refine ⟨rotate H m, ?_, ?_, ?_⟩
  · intro h
    rw [h, (colSq_eq_zero _).mpr rfl] at hnorm
    exact (sq_pos_of_ne_zero hn).ne hnorm
  · rw [hnorm, ← sq_abs s]
    exact (sq_lt_sq₀ (abs_nonneg _) hη.le).mpr hl
  · unfold f at hpow
    rw [he, rotate_integral H ψ.measurable, rotate_integral H (meas_decision t c)] at hpow
    exact hpow

/-- First claim of `prop:conditional` in the original coordinates for
every fixed t and positive scalar cutoff. Weakly lower size and weakly
higher power at every nonzero mean imply exactly the same power at all
means, ruling out strict improvement anywhere. -/
theorem admissible (t : V) {c : ℝ} (hc : 0 < c) (ψ : Test V)
    (hs : (∫ x, ψ.reject x ∂gaussian 0) ≤ ∫ x, decision t c x ∂gaussian 0)
    (hp : ∀ m : V, m ≠ 0 →
      (∫ x, decision t c x ∂gaussian m) ≤ ∫ x, ψ.reject x ∂gaussian m) :
    ∀ m : V, (∫ x, ψ.reject x ∂gaussian m) = ∫ x, decision t c x ∂gaussian m := by
  have he : ψ.reject =ᵐ[gaussian 0] decision t c := by
    by_contra hd
    obtain ⟨m, hm, _, hl⟩ := local_loss t hc ψ hs hd (show (0 : ℝ) < 1 from zero_lt_one)
    exact hl.not_ge (hp m hm)
  intro m
  exact integral_congr_ae ((gaussian_ac m 0).ae_le he)

/-- Conditional power of a full test at T=t and S mean m in
`prop:conditional`. -/
def powerAt (ψ : Test (Columns (n + 1))) (t m : V) : ℝ :=
  ∫ x, ψ.reject (x, t) ∂gaussian m

private def atT (ψ : Test (Columns (n + 1))) (t : V) : Test V :=
  ⟨fun x => ψ.reject (x, t), ψ.measurable.comp (measurable_id.prodMk measurable_const),
    fun _ => ψ.bounds _⟩

/-- `prop:conditional` stated for the project CLRT and arbitrary
measurable tests of both columns. Each fixed t is treated separately. -/
theorem clrt_admissible {c : ℝ → ℝ} (hc : Measurable c) (t : V)
    (hp : 0 < c (colSq t)) (ψ : Test (Columns (n + 1))) :
    let φ := asTest (clrt c hc) (n + 1)
    conditionalRejection ψ t ≤ conditionalRejection φ t →
    (∀ m : V, m ≠ 0 → powerAt φ t m ≤ powerAt ψ t m) →
    ∀ m : V, powerAt ψ t m = powerAt φ t m := by
  intro φ hs hpow
  have hd : decision t (c (colSq t)) = fun x => φ.reject (x, t) :=
    funext (decision_eq hc t)
  have h := admissible t hp (atT ψ t)
  rw [hd] at h
  exact h hs hpow

/-- The local loss in `prop:conditional` for the same CLRT evaluated
by the manuscript's column statistics, before selecting a common
first stage across t. -/
theorem clrt_local_loss {c : ℝ → ℝ} (hc : Measurable c) (t : V)
    (hp : 0 < c (colSq t)) (ψ : Test (Columns (n + 1))) {η : ℝ} (hη : 0 < η) :
    let φ := asTest (clrt c hc) (n + 1)
    conditionalRejection ψ t ≤ conditionalRejection φ t →
    (¬ (fun x => ψ.reject (x, t)) =ᵐ[gaussian 0] (fun x => φ.reject (x, t))) →
    ∃ m : V, m ≠ 0 ∧ colSq m < η ^ 2 ∧ powerAt ψ t m < powerAt φ t m := by
  intro φ hs hne
  have hd : decision t (c (colSq t)) = fun x => φ.reject (x, t) :=
    funext (decision_eq hc t)
  have h := local_loss (η := η) t hp (atT ψ t)
  rw [hd] at h
  exact h hs hne hη

end CLRT.FixedT
end
