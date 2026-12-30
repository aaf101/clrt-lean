module

public import CLRT.AnnulusExpandDamped
public import CLRT.AnnulusTaylor
public import CLRT.AnnulusHullBumpDefs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}

/-- x=t/B, u=1/B, h=√w, and the trial cutoff. -/
abbrev Point := ℝ × ℝ × ℝ × ℝ
abbrev Noise (n : ℕ) := Fin (n+2) → ℝ
abbrev Aug (n : ℕ) := Point × Noise n × ℝ × ℝ

abbrev x (p : Point) := p.1
abbrev u (p : Point) := p.2.1
abbrev h (p : Point) := p.2.2.1
abbrev trial (p : Point) := p.2.2.2

def strip (c : ℝ) := Ioo (1/3:ℝ) (7/2) ×ˢ Ioo (-1:ℝ) 1 ×ˢ Ioo (-1/2:ℝ) (1/2) ×ˢ Ioo (c/2) (2*c)
def compact (c : ℝ) := Icc (1/3:ℝ) (7/2) ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1/2:ℝ) (1/2) ×ˢ Icc (c/2) (2*c)
def wide : Set Point := Ioo (1/4:ℝ) 4 ×ˢ univ ×ˢ Ioo (-1:ℝ) 1 ×ˢ Ioi 0

theorem strip_open (c : ℝ) : IsOpen (strip c) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))

theorem compact_isCompact (c : ℝ) : IsCompact (compact c) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem wide_open : IsOpen wide :=
  isOpen_Ioo.prod (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioi))

theorem strip_compact (c : ℝ) : strip c ⊆ compact c :=
  Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

theorem compact_wide (hc : 0 < c) : compact c ⊆ wide := by
  rintro p ⟨⟨hx,hu⟩,_,⟨hh,hh'⟩,h₁,_⟩
  exact ⟨⟨by linarith,by linarith⟩,mem_univ _,⟨by linarith,by linarith⟩,
    (half_pos hc).trans_le h₁⟩

def shifted (p : Point) (y : Noise n) := Pi.single 0 (x p) + y

def radius (p : Point) (y : Noise n) := √(colSq (shifted p y))

def boundary (p : Point) :=
  trial p * (1-x p^2/(x p^2+u p^2*trial p)*h p^2)

def base (a : ℝ) (f : ℝ → ℝ) (p : Point) (y : Noise n) :=
  exp (-(a^2)/2) * f (radius p y) *
    cosh (a*√(boundary p)*(x p+y 0)/radius p y)

/-- Integrand on the boundary after reflection of the transverse
coordinate of the Gaussian increment. -/
def kernel (a : ℝ) (f : ℝ → ℝ) (p : Point) (z : Noise n) :=
  base a f p (u p • z) * cosh (a*h p*x p*z 1 / radius p (u p • z))

def mix (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (p : Point) :=
  ∫ z : Noise n, kernel a f p z ∂gaussian 0

def phase (a : ℝ) (p : Point) (y : Noise n) (ζ : ℝ) :=
  a * h p * x p * ζ / radius p y

def cost (a : ℝ) := 1+32*|a|

def capped (A t r : ℝ) := (expNegInvGlue (t/(A-r))+expNegInvGlue (t/(A+r)))/2

def damped (a : ℝ) (f : ℝ → ℝ) (q : Aug n) :=
  base a f q.1 q.2.1 * capped (cost a) q.2.2.1 (phase a q.1 q.2.1 q.2.2.2)

def embed (z : Noise n) : Point →ᴬ[ℝ] Aug n where
  toFun p := (p,u p • z,1/(1+‖z‖),z 1/(1+‖z‖))
  linear :=
    { toFun p := (p,u p • z,0,0)
      map_add' := by intros; simp [u,add_smul]
      map_smul' := by intros; simp [u,mul_smul] }
  map_vadd' := by intros; simp [u,add_smul]
  cont := by unfold u; fun_prop

theorem embed_bound (z : Noise n) : ‖(embed z).contLinear‖ ≤ 1+‖z‖ := by
  refine (embed z).contLinear.opNorm_le_bound (by positivity) ?_
  intro p
  change ‖(p,u p • z,(0:ℝ),(0:ℝ))‖ ≤ _
  have hu : ‖u p‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  change max ‖p‖ (max ‖u p • z‖ ‖((0:ℝ),(0:ℝ))‖) ≤ _
  rw [max_le_iff,max_le_iff,norm_smul,show ((0:ℝ),(0:ℝ)) = 0 from rfl,norm_zero]
  constructor
  · exact le_mul_of_one_le_left (norm_nonneg p) (le_add_of_nonneg_right (norm_nonneg z))
  exact ⟨by rw [mul_comm ‖u p‖]; exact mul_le_mul (by linarith) hu (norm_nonneg _) (by positivity),by positivity⟩

end Expansion

end CLRT.Annulus

