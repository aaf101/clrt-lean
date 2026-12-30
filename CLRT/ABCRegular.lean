module

public import CLRT.ABCGainSide
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common disk for all retained terms in `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory CLRT.Volterra CLRT.Singularity
namespace CLRT.ABC

def asTerm (s f : ℂ → ℂ) (ν : ℝ) (K : ℂ → ℝ → ℝ → ℂ) (P x : ℝ) : Term :=
  ⟨P,x,f,s,exponent ν,strip f (fun z => K z P x) ν P⟩

variable {V : Set ℂ} {s f : ℂ → ℂ} {K : ℂ → ℝ → ℝ → ℂ}
    {v b ν M N L r B δ P₀ R P x t : ℝ}

theorem asTerm_eq (s f : ℂ → ℂ) (ν : ℝ) (K : ℂ → ℝ → ℝ → ℂ)
    (hP : 0 < P) (x : ℝ) (z : ℂ) :
    (asTerm s f ν K P x).kernel z = (x:ℂ)^(s z) * K z P x := by
  unfold Term.kernel asTerm
  dsimp only
  rw [mul_comm (Complex.exp _),mul_assoc,mul_assoc,
    ← mul_assoc (Complex.exp _), unstrip f (fun z => K z P x) ν hP z]

structure Disks (V : Set ℂ) (s : ℂ → ℂ) (ν L M r B : ℝ) : Prop where
  radius : r ∈ Ioo (0:ℝ) (1/2)
  upper : M ≤ B
  incl : ∀ t ∈ Icc (1:ℝ) L, closedBall (t:ℂ) r ⊆ V
  root : ∀ t ∈ Icc (1:ℝ) L, ∀ z ∈ closedBall (t:ℂ) r, ‖s z‖ ≤ B
  power : ∀ t ∈ Icc (1:ℝ) L, ∀ z ∈ closedBall (t:ℂ) r, ‖exponent ν z‖ ≤ B

theorem Profile.disks (h : Profile V s f ν v b M N K) (hi : scales L ⊆ V) :
    ∃ r B, Disks V s ν L M r B := by
  obtain ⟨a,ha,hs⟩ := (compact_scales L).exists_cthickening_subset_open h.opened hi
  have hc : IsCompact (cthickening a (scales L)) := (compact_scales L).cthickening
  obtain ⟨B₁,h₁⟩ := hc.exists_bound_of_continuousOn (h.analytic_s.continuousOn.mono hs)
  obtain ⟨B₂,h₂⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (exponent ν) _ by unfold exponent; fun_prop)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min ha (by norm_num : (0:ℝ)<1/2))
  have hu (t) (ht : t ∈ Icc (1:ℝ) L) : closedBall (t:ℂ) r ⊆ cthickening a (scales L) :=
    (closedBall_subset_closedBall (hr'.le.trans (min_le_left _ _))).trans
      (closedBall_subset_cthickening (show (t:ℂ) ∈ scales L from ⟨t,ht,rfl⟩) a)
  refine ⟨r,max M (max B₁ B₂),⟨hr,hr'.trans_le (min_le_right _ _)⟩,le_max_left _ _,
    fun t ht => (hu t ht).trans hs,?_,?_⟩
  · exact fun t ht z hz => (h₁ z (hu t ht hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun t ht z hz => (h₂ z (hu t ht hz)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Every retained evaluation satisfies all the hypotheses of
`lem:singularity` at every possible endpoint. -/
theorem Profile.retained_regular (h : Profile V s f ν v b M N K)
    (hf : f = id ∨ f = fun z => 1-1/z)
    (hd : Disks V s ν L M r B) (ht : t ∈ Icc (1:ℝ) L)
    (hN : N ≤ R) (h₀ : P₀ ≤ R) (hp : keepAt v δ R P x) :
    (asTerm s f ν K P x).Regular t r b B δ P₀ := by
  obtain ⟨hx,hP,he⟩ := hp
  have hi := hd.incl t ht
  have ha := h.regular P (hN.trans hP) x (Ioc_subset_Icc_self hx)
  have hx' := hx.2.trans h.angle.2.le
  refine ⟨h₀.trans hP,⟨hx.1,hx'⟩,?_,hf,h.analytic_s.mono hi,?_,ha.analytic.mono hi,
    hd.root t ht,hd.power t ht,fun z hz => (ha.bound z (hi hz)).trans hd.upper,
    ha.lower _ (hi (mem_closedBall_self hd.radius.1.le)),
    fun l hl => ⟨h.real l (hi hl),exponent_real _ _,ha.real _ (hi hl)⟩⟩
  · change |Real.log x| ≤ δ*P
    rw [abs_of_nonpos (Real.log_nonpos hx.1.le hx')]
    have hg := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hg
    linarith
  · intro z _
    change AnalyticAt ℂ (fun a : ℂ => a * (ν:ℂ) / 2) z
    exact (analyticAt_id.fun_mul analyticAt_const).div_const

end CLRT.ABC
