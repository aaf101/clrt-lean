module

public import CLRT.UpperSmallAnalytic
public import CLRT.UpperSmallDisk

/-!
# Uniform normalization by the squared shift

The uniform bound on the unnormalized supremum controls the real
profile at a fixed second mean. When the first shift is small, replacing
it by any other first shift reduces the squared signal by at most one.
Repeated disk interpolation then gives the normalized estimate.
-/

@[expose] public section
noncomputable section

open Metric Set Filter Topology
namespace CLRT.Upper
open Rates FirstOrder

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem profile_estimate {T c R a b : ℝ} (hc : c ∈ Ioc (0:ℝ) 1)
    (h : ∀ w ≥ T, G C n hα w ≤ Real.exp (-c*w^2))
    (hR : T+1 ≤ R) (ha : |a| ≤ 1) (he : a^2+b^2 = R^2)
    {ψ : Test (Columns (n+2))} (hψ : feasible C n hα ψ)
    {u : Fin (n+2) → ℝ} (hu : colSq u = 1) (t : ℝ) :
    gain (columnsLaw (t • u) (b • u)) ψ (clrtLevel n hα).1 ≤
      (2 * Real.exp 1) * Real.exp (-c*R^2) := by
  let w := Real.sqrt (t^2+b^2)
  have hw : t^2+b^2 = w^2 := (Real.sq_sqrt (by positivity)).symm
  have hw' : R^2 - 1 ≤ w^2 := by
    nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2,sq_nonneg t]
  have ht : T ≤ w := by
    have hn : 0 ≤ w := Real.sqrt_nonneg _
    by_contra! hn'
    nlinarith
  refine (le_G hψ hw hu).trans ((h w ht).trans ?_)
  have hle : -c * w^2 ≤ 1 + -c*R^2 := by
    linarith [mul_le_mul_of_nonneg_left hw' hc.1.le,hc.2]
  refine (Real.exp_le_exp.mpr hle).trans ?_
  rw [Real.exp_add]
  gcongr
  linarith [Real.exp_pos 1]

private theorem disk_initial {f : ℂ → ℂ} (hb : ∀ z, ‖f z‖ ≤ 2 * Real.exp (z.im^2/2)) :
    ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ 2 * Real.exp 1 := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have h := (Complex.abs_im_le_norm z).trans hz
  refine (hb z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]

private theorem on_small_shifts {c d : ℝ} (hc : c ∈ Ioc (0:ℝ) 1) (hd : d < c)
    (h : ∀ᶠ R : ℝ in atTop, G C n hα R ≤ Real.exp (-c*R^2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a^2+b^2 = R^2 → |a| ≤ r →
        gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
          a^2 * ((16*Real.exp 1/r^2) * Real.exp (-d*R^2)) := by
  obtain ⟨r,hr,hb⟩ := disk_rate hc.1 hd
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨r,hr.1,?_⟩
  filter_upwards [eventually_ge_atTop (T+1)] with R hR
  intro ψ hψ a b u hu he ha
  obtain ⟨f,hf,he',hbig⟩ := analytic_gain u hu (b • u) ψ (clrtLevel n hα).1
  have hz : f 0 = 0 := by simpa only [Complex.ofReal_zero,zero_smul,feasible_null hψ] using he' 0
  have hs (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      ‖f t‖ ≤ 2 * Real.exp 1 * Real.exp (-c*R^2) := by
    rw [he',Complex.norm_real,Real.norm_of_nonneg (feasible_nonneg hψ t b u hu)]
    exact profile_estimate hc hT hR (ha.trans hr.2) he hψ hu t
  have hbound := hb (R := R) (K := 2 * Real.exp 1) (by positivity) f hf (disk_initial hbig) hs
  refine (quadratic_bound hr.1 hf hz he' (fun t => feasible_nonneg hψ t b u hu)
    hbound ha).trans_eq ?_
  ring

private theorem absorb_constant {c d : ℝ} (h : d < c) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, K * Real.exp (-c*R^2) ≤ Real.exp (-d*R^2) := by
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (sub_pos.mpr h))
  filter_upwards [ht.eventually (eventually_ge_atTop K)] with R hR
  rw [show -d * R^2 = (c-d) * R^2 + -c * R^2 by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le

/-- `sec:logproof`, `eq:uniformsharp`. An exponential upper bound for
the unrestricted supremum implies the stronger estimate with the
factor a², uniformly over tests, directions and all nonzero shifts. -/
theorem normalized (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      G C n hα R ≤ Real.exp (-(1/4-ε)*R^2)) :
    UniformUpper C n hα := by
  intro ε hε
  let δ := min (ε/4) (1/8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have he : δ ≤ ε/4 := min_le_left _ _
  have hc : 1/4-δ ∈ Ioc (0:ℝ) 1 := by
    have hl : δ ≤ 1/8 := min_le_right _ _
    constructor <;> linarith
  obtain ⟨r,hr,hs⟩ := on_small_shifts hc (d := 1/4-2*δ) (by linarith) (h δ hδ)
  have hd : 1/4-ε < 1/4-2*δ := by linarith
  have hc' : 1/4-ε < 1/4-δ := by linarith
  filter_upwards [hs,h δ hδ,absorb_constant hd (16*Real.exp 1/r^2),
    absorb_constant hc' (1/r^2)] with R hs' hR hsmall hlarge
  intro ψ hψ a b u hu _ heq
  rcases le_total |a| r with ha | ha
  · exact (hs' ψ hψ a b u hu heq ha).trans (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _))
  · have hr' : r^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hr.le ha 2
    refine (le_G hψ heq hu).trans (hR.trans ?_)
    calc
      _ = r^2 * (1/r^2 * Real.exp (-(1/4-δ)*R^2)) := by field_simp
      _ ≤ _ := mul_le_mul hr' hlarge (by positivity) (sq_nonneg _)

end CLRT.Upper
