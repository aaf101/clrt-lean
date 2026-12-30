module

public import CLRT.RateClasses

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Rates
open FirstOrder Inversion

variable {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {n k : ℕ}
variable {C : Coordinates} {ψ : Test (Columns (n+2))} {a b R : ℝ}

theorem le_G (hw : feasible C n hα ψ) (hR : a^2+b^2 = R^2)
    {u : Fin (n+2) → ℝ} (hu : colSq u = 1) :
    gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤ G C n hα R :=
  le_csSup (values_bdd _ _ _ _ fun μ _ χ => (gain_mem μ χ _).2)
    ⟨ψ,hw,a,b,hR,u,hu,rfl⟩

theorem le_I (hw : feasible C n hα ψ) (hi : invariant ψ) (hR : a^2+b^2 = R^2)
    {u : Fin (n+2) → ℝ} (hu : colSq u = 1) :
    gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤ I C n hα R :=
  le_csSup (values_bdd _ _ _ _ fun μ _ χ => (gain_mem μ χ _).2)
    ⟨ψ,⟨hw,hi⟩,a,b,hR,u,hu,rfl⟩

theorem le_D (hw : feasible C n hα ψ) (hR : a^2+b^2 = R^2)
    {u : Fin (n+2) → ℝ} (hu : colSq u = 1) :
    disagreement (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤ D C n hα R :=
  le_csSup (values_bdd _ _ _ _ fun μ _ χ => (disagreement_mem μ χ _).2)
    ⟨ψ,hw,a,b,hR,u,hu,rfl⟩

theorem I_le_G (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    I C n hα R ≤ G C n hα R := by
  refine csSup_le (values_nonempty 0 _ _ _ _ ⟨feasible_self C n hα,invariant_data _⟩) ?_
  rintro x ⟨ψ,⟨hw,_⟩,a,b,he,u,hu,rfl⟩
  exact le_G hw he hu


theorem G_le_D (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    G C n hα R ≤ D C n hα R := by
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro x ⟨ψ,hw,a,b,he,u,hu,rfl⟩
  refine le_trans ?_ (le_D hw he hu)
  let P := columnsLaw (a • u) (b • u)
  let φ := (clrtLevel n hα).1
  have hi := (ψ.integrable P).sub (φ.integrable P)
  have h := integral_mono hi hi.abs (fun y => le_abs_self _)
  rw [integral_sub' (ψ.integrable P) (φ.integrable P)] at h
  exact h

theorem D_le_one (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    D C n hα R ≤ 1 := by
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro x ⟨ψ,hw,a,b,he,u,hu,rfl⟩
  exact (disagreement_mem _ _ _).2

theorem invariant_power {χ : Test (Columns k)} (hi : invariant χ)
    (a b : ℝ) {u v : Fin k → ℝ} (hu : colSq u = 1) (hv : colSq v = 1) :
    (∫ y, χ.reject y ∂columnsLaw (a • u) (b • u)) =
      ∫ y, χ.reject y ∂columnsLaw (a • v) (b • v) := by
  obtain ⟨H,hH⟩ := rotate_exists u v (hu.trans hv.symm)
  let h (m : Fin k → ℝ) : MeasurePreserving (rotate H)
      (Conditional.gaussian m) (Conditional.gaussian (rotate H m)) :=
    ⟨rotate_measurable H,rotate_shift H m⟩
  have hp := (h (a • u)).prod (h (b • u))
  have e := integral_map_of_stronglyMeasurable
    (μ := (Conditional.gaussian (a • u)).prod (Conditional.gaussian (b • u)))
    hp.measurable χ.measurable.stronglyMeasurable
  rw [hp.map_eq,rotate_smul,rotate_smul,hH] at e
  refine Eq.trans ?_ e.symm
  exact integral_congr_ae (ae_of_all _ fun p => (hi H p.1 p.2).symm)

theorem invariant_wap_bound (hw : feasible C n hα ψ) (hI : invariant ψ)
    {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) (R : ℝ) :
    fixedWAP C w ψ R - fixedWAP C w (clrtLevel n hα).1 R ≤ I C n hα R := by
  have hwi : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  have h := Oracle.wap_gain 0 C hn hi ψ (clrtLevel n hα).1 R
    (F := fun _ => I C n hα R) (hwi.const_mul _) (fun a b he u hu =>
      ⟨feasible_nonneg hw a b u hu,le_I hw hI he.symm hu⟩)
  simpa only [integral_const_mul,hi,mul_one] using h.2

end CLRT.Rates
