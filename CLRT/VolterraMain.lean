module

public import CLRT.VolterraExponent
public import CLRT.VolterraDiagonalDomain
public import CLRT.VolterraScalarRaw
public import CLRT.VolterraInitialRegular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Volterra weights for the moving critical value

An analytic calibration density, real on the integration interval
with the required value at zero, suffices for `eq:volterra`. The
choice of a common neighborhood precedes the choice of time and index.
-/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Volterra

variable {U : Set ℂ} {s F : ℂ → ℂ} {c d L ε R A ν : ℝ}

private theorem initial_domain (h : Branch U s c L)
    (hc : 1 < c) (hd : d ∈ Ioo (0:ℝ) 1) (hR : d < R) (hν : 0 < ν) :
    ∃ V W : Set ℂ, Branch V s c L ∧ V ⊆ U ∧ IsOpen W ∧
      Complex.ofReal '' Icc (0:ℝ) d ⊆ W ∧
      (∀ z ∈ V, ∀ y ∈ W, ‖y‖ < R ∧ ‖y‖ < z.re ∧ D (s z) z c y ≠ 0) ∧
      (∀ z ∈ V, ν/4 ≤ (exponent ν z).re) ∧
      ∀ z ∈ V, ‖exponent ν z‖ < 1 + (exponent ν z).re := by
  obtain ⟨T,W,hT,hW,ht,hu,hw,hp⟩ := h.diagonal hc hd.2 hR
  obtain ⟨V,hV,hv,hsub,hb,hr⟩ := exponent_domain hT ht hν
  exact ⟨V,W,h.restrict hV hv (hsub.trans hu),hsub.trans hu,hW,hw,
    fun _ hz => hp _ (hsub hz),hb,hr⟩

/-- The singular first equation of `eq:volterra` admits a normalized
solution on a common neighborhood of the target interval. -/
theorem Branch.seed (h : Branch U s c L) (hc : 1 < c) (hd : d ∈ Ioo (0:ℝ) 1)
    (hR : d < R) (hν : 0 < ν) (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R)) (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A)
    (h₀ : F 0 = (ν:ℂ)*c/2) (hr : ∀ x ∈ Icc (0:ℝ) d, (F x).im = 0) :
    ∃ V g H, Branch V s c L ∧ V ⊆ U ∧ Seed V F s g c d ν (ν/4) H := by
  obtain ⟨T,W,hT,hu,hW,hw,hp,hl,hb⟩ := initial_domain h hc hd hR hν
  have hz : (0:ℂ) ∈ W := hw ⟨0,⟨le_rfl,hd.1.le⟩,Complex.ofReal_zero⟩
  obtain ⟨hcont,hy,hz'⟩ := initial_regular hA hf hF hT.opened hW hT.analytic hp
  let f := fun z y t => initial F (s z) z c y t
  have hi (z : ℂ) (hzt : z ∈ T) (t : ℝ) (_ : t ∈ Icc 0 1) :
      f z 0 t = exponent ν z := by
    have he := hp z hzt 0 hz
    exact initial_zero h₀ he.2.2 (fun h' => by rw [h'] at he; simpa using he.2.1) t
  obtain ⟨V,hV,hv,ht,g,H,hH,hc',hg₀,hg,ha,hr',he⟩ :=
    scalar_raw (f := f) hT.opened hW hz hcont hy hz' hw hd.1 hT.contains hi
      (analytic_exponent ν T) (by positivity : 0 < ν/4) hl hb
  refine ⟨V,g,H,hT.restrict hV hv ht,ht.trans hu,by positivity,hH,
    fun _ h' => hl _ (ht h'),?_,hc',hg₀,hg,ha,?_,he⟩
  · intro z hv' y hy'
    exact (hp z (ht hv') _ (hw ⟨y,hy',rfl⟩)).2.2
  · intro t h'
    refine hr' _ h' (exponent_real ν t) ?_
    intro x hx u h₁
    have hm := (hp t (ht h') _ (hw ⟨d,⟨hd.1.le,le_rfl⟩,rfl⟩)).2.1
    rw [Complex.norm_of_nonneg hd.1.le,Complex.ofReal_re] at hm
    have hr₀ := initial_real hr (s t).re t c hm hx h₁
    rw [hT.real_value (ht h')] at hr₀
    exact hr₀

/-- `eq:volterra` in `lem:flat`. The weights exist for every ε > 0
and every analytic calibration density with the required normalization
and reality. One family solves the whole infinite system on the same
open neighborhood of [1,L]. -/
theorem volterra (L : ℝ) (hc : 1 < c) (hd : d ∈ Ioo (0:ℝ) 1)
    (hν : 0 < ν) (he : 0 < ε) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (h₀ : F 0 = (ν:ℂ)*c/2) (hr : ∀ x ∈ Icc (0:ℝ) d, (F x).im = 0) :
    ∃ U s w, Branch U s c L ∧ Solution U F s w c d ν ε := by
  obtain ⟨R,hR,h₁⟩ := exists_between hd.2
  have hsub := closedBall_subset_ball h₁ (x := (0:ℂ))
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0
    (mem_closedBall_self (hd.1.trans hR).le))
  have hf' := hf.mono (ball_subset_closedBall.trans hsub)
  have hF := fun z hz => hA z (ball_subset_closedBall hz)
  obtain ⟨T,s,hs⟩ := branch_exists hc L
  obtain ⟨V,C,J,hV,_,hp⟩ := hs.higher hc hd.2 hR ha hF he
  obtain ⟨U,g,H,hU,hu,h⟩ := hV.seed hc hd hR hν ha hf' hF h₀ hr
  exact ⟨U,s,_,hU,h.solution hU (hp.restrict hu) he (Ioo_subset_Icc_self hd)
    hR ha hf' hF hr⟩

end CLRT.Volterra
