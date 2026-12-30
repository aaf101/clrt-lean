module
public import CLRT.AnnulusTailTaper
public import CLRT.AnnulusCriticalQ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real WithLp
namespace CLRT.Annulus.Tail
open Conditional (gaussian)
open FirstOrder

variable {n k J : ℕ} {α a M R δ B : ℝ} {W : ℝ → ℝ}

variable {K : Columns (n+2) → ℝ} {m : ℕ} {A : ℝ}


variable {ν : ℕ} {P : ℕ → ℝ → ℝ}

theorem taper_compare (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (M : ℕ)
    (hr : ∀ j ≤ J, RegularProfile (n+1) (P j)) {B t d : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hd : d ∈ Icc 0 (t^2)) :
    let W := tapered J M P B
    let Wp := fun r => max (W r) 0
    let Wn := fun r => max (-W r) 0
    boundaryValue (n:=n) (quadratic Wp) α t d - boundaryValue (n:=n) (quadratic Wn) α t d =
      (d/t^2) * quadraticCoeff (heat n W) t (knownCritical n α (t^2)) := by
  intro W Wp Wn
  have hf : RadialWeight Wp :=
    tapered_radial (fun i hi => (hr i hi).smooth.continuous) M hB
  have hg : RadialWeight Wn := negative_radial M hr hB
  have hs : Wp-Wn = W := by
    ext r
    simp only [Wp,Wn,Pi.sub_apply]
    rcases le_total (W r) 0 with hh|hh
    · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]; ring
    · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),sub_zero]
  have hw : d/t^2 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hd.1 (sq_nonneg t),(div_le_one (by positivity)).mpr hd.2⟩
  have he : t^2*(d/t^2) = d := by field_simp
  have h₁ := quadratic_affine n hα hf ht hw
  have h₂ := quadratic_affine n hα hg ht hw
  rw [he] at h₁ h₂
  obtain ⟨h,h',h''⟩ := signed_heat n hf hg
  rw [hs] at h h' h''
  rw [boundaryValue,boundaryValue,Reserve.Y,h₁,h₂]
  unfold quadraticCoeff
  rw [h'',h',h]
  simp only [Pi.sub_apply]
  ring

end CLRT.Annulus.Tail

