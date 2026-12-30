module

public import CLRT.AnnulusQEnvelope
public import CLRT.AnnulusTailBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise bounds on the core in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

open MeasureTheory Tail Real ABC
variable {B C D α : ℝ} {N M : ℕ} {A P : ℕ → ℝ → ℝ}

def qResidual (n J M : ℕ) (P A : ℕ → ℝ → ℝ) (α B : ℝ) (p : Columns (n+2)) :=
  let W := fun r => max (tapered J M P B r) 0
  |boundaryValue (n:=n) (quadratic W) α (strength p.2) (dStat p) + target n J α B A p|

def clipResidual (n J M : ℕ) (P : ℕ → ℝ → ℝ) (α B : ℝ) (p : Columns (n+2)) :=
  let W := fun r => max (-tapered J M P B r) 0
  |boundaryValue (n:=n) (quadratic W) α (strength p.2) (dStat p)|

def qValue (n J M : ℕ) (P : ℕ → ℝ → ℝ) (α B x : ℝ) :=
  quadraticCoeff (heat n (tapered J M P B)) (B*x) (knownCritical n α ((B*x)^2))

theorem qResidual_bound (hα : α ∈ Ioo (0:ℝ) 1) (he : α = alphaZero)
    (hr : ∀ j ≤ J, RegularProfile (n+1) (P j)) (hB : 0 < B)
    (hl : (log B)^2 ≤ B^2/64) {p : Columns (n+2)}
    (hp : p ∈ core (n+2) B (4*B^M)) :
    qResidual n J M P A α B p ≤ clipResidual n J M P α B p +
      |dStat p/(strength p.2)^2 * (assembled J A B (strength p.2/B) +
        qValue n J M P α B (strength p.2/B))| := by
  obtain ⟨ht,_,hd⟩ := core_bounds hB hl hp
  have hh := taper_compare n hα M hr hB ht
    (show dStat p ∈ Icc 0 ((strength p.2)^2) from
      ⟨dStat_nonneg p,by linarith [sq_nonneg (strength p.2)]⟩)
  dsimp only [qResidual,clipResidual,target,qValue] at *
  rw [ite_eq_left he,mul_div_cancel₀ _ hB.ne',eq_add_of_sub_eq hh,add_comm _ (boundaryValue _ _ _ _),add_assoc,
    add_comm (_ * quadraticCoeff _ _ _) _,←mul_add]
  exact abs_add_le _ _


theorem qResidual_priced (hα : α ∈ Ioo (0:ℝ) 1) (he : α = alphaZero)
    (ha : ∀ j ≤ J, RegularBump (A j))
    (hr : ∀ j ≤ J, RegularProfile (n+1) (P j)) (hB : 4 ≤ B)
    (hl : (log B)^2 ≤ B^2/64) (hM : 2 ≤ M)
    (hC : 0 < C) (hD : 0 < D)
    (h₁ : ∀ x ≥ (1/2:ℝ), 2*(B*x) ≤ B^M →
      |assembled J A B x + qValue n J M P α B x| * x^(n+1+2) ≤ C*(1/B^2)^(J+1))
    (h₂ : ∀ x ≥ (1/2:ℝ), |qValue n J M P α B x| * x^(n+1) ≤ D)
    {p : Columns (n+2)} (hp : p ∈ core (n+2) B (4*B^M)) :
    qResidual n J M P A α B p ≤ clipResidual n J M P α B p +
      (priced n (2*(J+1)) 1 (4*C) B (4*B^M) p + priced n 0 M D B (4*B^M) p) := by
  have hb : 0 < B := by linarith
  obtain ⟨_,hd,_⟩ := core_bounds hb hl hp
  have hd' : dStat p ∈ Icc 0 (B^2) := ⟨dStat_nonneg p, by linarith [sq_nonneg B]⟩
  have hx : 1/2 ≤ strength p.2 / B := (le_div_iff₀ hb).mpr (by linarith [hp.1.1])
  apply (qResidual_bound hα he hr hb hl hp).trans
  apply add_le_add_right
  rcases le_or_gt (2*strength p.2) (B^M) with hc|hc
  · have h₃ : 2*(B*(strength p.2/B)) ≤ B^M := by rw [mul_div_cancel₀ _ hb.ne']; exact hc
    exact le_add_of_le_of_nonneg (inside_price n J hb hp.1 hd' (h₁ _ hx h₃))
      (priced_nonneg n 0 M hD hb _ p)
  have ht := pow_le_pow_right₀ (show 1 ≤ B by linarith) hM
  have hh : 2*B ≤ strength p.2 := by nlinarith
  have hu : strength p.2 ∈ Icc (B^M/2) (4*B^M) := ⟨by linarith,hp.1.2⟩
  rw [assembled_zero ha hb hh,zero_add]
  exact le_add_of_nonneg_of_le (priced_nonneg n _ _ (by positivity) hb _ p)
    (outside_price n M hb hu hd' (h₂ _ hx))


theorem qResidual_meas (hα : α ∈ Ioo (0:ℝ) 1) (he : α = alphaZero)
    (ha : ∀ j ≤ J, RegularBump (A j))
    (hr : ∀ j ≤ J, RegularProfile (n+1) (P j)) (hB : 0 < B) (M : ℕ) :
    Measurable (qResidual n J M P A α B) := by
  have hw := tapered_radial (fun j hj => (hr j hj).smooth.continuous) M hB
  have hm := boundary_meas (quadratic_symmetric (k:=n+2) hw.meas).meas hα
  have ht : Measurable (fun p : Columns (n+2) => strength p.2) := by
    unfold strength colSq
    fun_prop
  have hg : Measurable (target n J α B A) := by
    unfold target
    simp only [ite_eq_left he]
    exact (dStat_measurable.div (ht.pow_const 2)).mul
      ((assembled_continuous (fun j hj => (ha j hj).smooth.continuous) B).measurable.comp ht)
  unfold qResidual
  simp only [← Real.norm_eq_abs]
  exact (hm.add hg).norm

theorem qResidual_nonneg (n J M : ℕ) (P A : ℕ → ℝ → ℝ) (α B : ℝ)
    (p : Columns (n+2)) : 0 ≤ qResidual n J M P A α B p :=
  abs_nonneg _

end Critical
end CLRT.Annulus
