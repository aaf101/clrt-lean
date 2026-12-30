module

public import CLRT.AngularLag
public import CLRT.AngularLagAssembleMoment
public import CLRT.AngularLagAssembleCross
public import CLRT.VolterraCancellation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the angular cancellation

After cancellation on the common segment, the missing segment and the
two calibration errors have a common exponential bound. The geometric
decay of its coefficients then allows summation over angular orders.
-/

@[expose] public section
noncomputable section
open Set Filter CLRT.Kummer
namespace CLRT.Volterra

private theorem assembled_order {q d v U a ρ C K : ℝ} {ω s L c y : ℂ} {w : ℕ → ℝ → ℂ}
    {F : ℂ → ℂ} (hd : d ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) (hω : a ≤ ω.re) (hL : d < L.re) (hU : U ∈ Icc 0 q)
    (hs₀ : -1 < s.re) (hs₁ : s.re < 0)
    (hρ : 0 < ρ) (hC : 0 < C) (hK : 0 < K)
    (hf : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hw : ∀ m, ContinuousOn (w m) (Icc 0 d))
    (he : ∀ m, ∀ x ∈ Icc 0 d, Equation F s L c ω w m x) (j : ℕ)
    (hb : ∀ ξ ∈ Icc (0:ℝ) d, ∀ r ∈ Icc (0:ℝ) d,
      ‖lagCoeff F s L c w j ξ r‖ * (v*(L.re-ξ))^j ≤ C*ρ^j)
    (hr : ∀ ξ ∈ Icc (0:ℝ) d, ‖B s (L-ξ) y (fun m => w m ξ) j - B s (L-ξ) c (fun m => w m ξ) j -
      (∫ r in (0:ℝ)..d, (Real.exp (-q*r/2):ℂ)*lagCoeff F s L c w j ξ r)‖ * (v*(L.re-ξ))^j ≤
        C*ρ^j*Real.exp (-q*d/2))
    (hm : ∀ ξ ∈ Icc (0:ℝ) d, ‖moment s (v*(L.re-ξ)) U j‖ ≤ K*(1+q)*(v*(L.re-ξ))^j ∧
      ∀ r ∈ Icc (0:ℝ) (d-ξ), ‖moment s (v*(L.re-ξ)) U j - moment s (v*(L.re-(ξ+r))) U j‖ ≤
        K*Real.exp (-(v*(L.re-(ξ+r)))*U/2)*(v*(L.re-ξ))^j) :
    ‖outer ω q d (fun ξ => B s (L-ξ) y (fun m => w m ξ) j * moment s (v*(L.re-ξ)) U j)‖ ≤
       (1+2*d) * (C*ρ^j*(K*(1+q))*Real.exp (-min (d*q) (v*U*L.re)/2)) / a := by
  have hq := hU.1.trans hU.2
  have hmc : ContinuousOn (fun ξ : ℝ => moment s (v*(L.re-ξ)) U j) (Icc 0 d) :=
    (moment_continuous hs₀ hs₁ U j).comp (f := fun ξ : ℝ => v*(L.re-ξ)) (by fun_prop)
      (fun _ hξ => mul_pos hv.1 (sub_pos.mpr (hξ.2.trans_lt hL)))
  have hLgc := lagCoeff_continuous (s := s) (c := c) hd.2 hL hf hw j
  have hcancel := fun x hx => coefficient_cancellation (s := s) (c := c) hd.2 hL hf
    (ha.trans_le hω) hw hx (fun m => he m x hx) j
  refine outer_cancellation ⟨hd.1,hd.2.le⟩ hq ha hω (by positivity)
    (B_continuous (s := s) (c := y) hL hw j) (B_continuous (s := s) (c := c) hL hw j)
    hmc hLgc hcancel ?_ ?_ ?_
  · intro ξ hξ
    exact lag_calibration_product (by positivity : 0 ≤ C*ρ^j) (by positivity : 0 ≤ K*(1+q))
       (hr ξ hξ) (hm ξ hξ).1 _
  · intro ξ hξ r hξr
    have hr' : r ∈ Icc (0:ℝ) d := ⟨hξr.1,hξr.2.trans (sub_le_self d hξ.1)⟩
    exact assemble_cross hU hv hL hC hK hρ hξ hξr (hb ξ hξ r hr') ((hm ξ hξ).2 r hξr)
  · intro ξ hξ r hr'
    have hrd : r ∈ Icc (0:ℝ) d := ⟨(sub_nonneg.mpr hξ.2).trans hr'.1,hr'.2⟩
    exact lag_tail_product hq (by positivity : 0 ≤ C*ρ^j) (by positivity : 0 ≤ K*(1+q))
      hr'.1 (hb ξ hξ r hrd) (hm ξ hξ).1 _

private theorem lag_sum {G : ℕ → ℂ} {g : ℂ} {C K ρ q d a z : ℝ}
    (hρ : ρ ∈ Ioo (0:ℝ) 1) (hg : HasSum G g)
    (hb : ∀ j, ‖G j‖ ≤ (1+2*d)*(C*ρ^j*(K*(1+q))*Real.exp (-min (d*q) z/2))/a) :
    ‖g‖ ≤ (1+2*d)*(C*(1-ρ)⁻¹*K)/a * (1+q)*Real.exp (-min (d*q) z/2) := by
  have hgeo := hasSum_geometric_of_lt_one hρ.1.le hρ.2
  have hmajor := ((((hgeo.mul_left C).mul_right (K*(1+q))).mul_right
    (Real.exp (-min (d*q) z/2))).mul_left (1+2*d)).div_const a
  exact (hg.norm_le_of_bounded hmajor hb).trans_eq (by ring)

/-- `lem:flat`. The transformed density is continuous along the outer interval
and its weighted integral satisfies the minimum of the two decay rates. -/
theorem outer_density_bound (n : ℕ) {α d v W ε a S p : ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hW : 0 ≤ W) (he : v*(1+Real.exp ε)<1) (ha : 0 < a) (hS : 0 < S)
    (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    let c := zStar hα^2
    let F := Laplace.C₀ n hα
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
      ∀ s L ω : ℂ, ‖s+1/2‖ ≤ 1 → -1+p ≤ s.re → s.re ≤ -p →
      d+a ≤ L.re → ‖L‖ ≤ S → a ≤ ω.re →
      ∀ w : ℕ → ℝ → ℂ, (∀ m, ContinuousOn (w m) (Icc 0 d)) →
      (∀ m, ∀ x ∈ Icc 0 d, ‖w m x‖ ≤ W * Real.exp (ε*m)) →
      (∀ m, ∀ x ∈ Icc 0 d, Equation F s L c ω w m x) → ∀ U ∈ Icc (0:ℝ) q,
      ContinuousOn (fun ξ : ℝ =>
        transformed s (L-ξ) (knownCritical n α q) (fun m => w m ξ) v U) (Icc 0 d) ∧
      ‖outer ω q d (fun ξ => transformed s (L-ξ) (knownCritical n α q) (fun m => w m ξ) v U)‖ ≤
        C*(1+q)*Real.exp (-min (d*q) (v*U*L.re)/2) := by
  intro c F
  obtain ⟨ρ,hρ,C,hC,h⟩ := lag_bounds n hα hd hv hW he ha hS
  obtain ⟨K,hK,hm⟩ := lag_moments hp ha hv.1 S
  have hpos := sub_pos.mpr hρ.2
  have hd' := hd.1
  refine ⟨(1+2*d)*(C*(1-ρ)⁻¹*K)/a,by positivity,?_⟩
  filter_upwards [h] with q hq
  intro s L ω hs hs₀ hs₁ hL hS' hω w hw hW' hE U hU
  have h₀ : -1 < s.re := by linarith [hp.1]
  have h₁ : s.re < 0 := by linarith [hp.1]
  have hl : d < L.re := by linarith
  have hq₀ := hU.1.trans hU.2
  have hcoef := hq s L hs hL hS' w hw hW'
  have hm' := hm s L.re d U q hs₀ hs₁ hL ((Complex.re_le_norm _).trans hS') hU
  obtain ⟨hsum,hcont⟩ := outer_transformed (c := (knownCritical n α q : ℂ)) (C := C)
    (K := K*(1+q)) (U := U) q hd (ha.trans_le hω) hv.1 he hs h₀ h₁ hl hw hW' hρ
    (by positivity) (fun j ξ hx => (hcoef j ξ hx).1) (fun j ξ hx => (hm' j ξ hx).1)
  refine ⟨hcont,lag_sum hρ hsum ?_⟩
  intro j
  exact assembled_order hd hv ha hω hl hU h₀ h₁ hρ.1 hC hK (Laplace.lemma_cal n hα).1 hw hE j
    (fun ξ hx => (hcoef j ξ hx).2.1) (fun ξ hx => (hcoef j ξ hx).2.2) (hm' j)

end CLRT.Volterra
