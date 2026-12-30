module

public import CLRT.CriticalRightLag
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise fixed-angle identities before the lag integral in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra CLRT.Kummer CLRT.AngularMixture CLRT.FirstOrder
namespace CLRT.ABC.FixedAngle

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {t α η D ν ε v x q c d : ℝ} {z : ℂ}

variable {n k i : ℕ} {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {l ξ σ : ℝ}

def gapTerm (n : ℕ) (α : ℝ) (ψ φ : Test (Columns (n+2))) (x : ℝ) (l : ℂ)
    (p : Columns (n+2)) :=
  (↑(ψ.reject p - φ.reject p):ℂ) * (J l (colSq p.2) (yBound n α p) (dStat p) x -
    J l (colSq p.2) (yStat p) (dStat p) x) / (x:ℂ)

def dataTerm (n : ℕ) (α : ℝ) (ψ φ : Test (Columns (n+2))) (x : ℝ) (l : ℂ)
    (p : Columns (n+2)) :=
  (↑(ψ.reject p - φ.reject p):ℂ) * (J l (colSq p.2) (yStat p) (dStat p) x -
    J l (colSq p.2) (yRef n α p) 0 x) / (x:ℂ)

/-- Specialize the path representation to a constant leading angular
amplitude, removing the common nonzero power. -/
theorem gap_path (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hx : x ∈ Ioc (0:ℝ) 1) (l : ℂ) (p : Columns (n+2)) :
    gapTerm n α ψ (clrtLevel n hα).1 x l p =
      ∫ u in Ioc (0:ℝ) 1, ∫ r in Ioc (0:ℝ) 1,
        four (fun i σ => loss n hα ψ x i σ l) (p,u,r) := by
  let a := fun _ : ℂ => (-1/2:ℂ)
  let b := fun (_ : ℂ) (m : ℕ) (_ : ℝ) => if m = 0 then (1:ℂ) else 0
  have hb : amplitude (a (l+1)) (fun m => b (l+1) m 1) x = 1 := by
    simp only [amplitude,a,b,show -(-1/2:ℂ)-1/2 = 0 by ring,Complex.cpow_zero,
      one_mul,ite_mul,zero_mul,tsum_ite_eq, pow_zero]
  have h := diffTerm_path n hα ψ a b 0 (l+1) p 1 hx
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hn : (x:ℂ)^(a (l+1)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hx')
  apply mul_left_cancel₀ hn
  rw [← integral_const_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [gapTerm, diffTerm,factor,Complex.cpow_sub _ _ hx',Complex.cpow_one,
      Complex.ofReal_one,Complex.one_cpow,one_mul,add_sub_cancel_right,hb]
    ring
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro u _
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [four,lossAtom,loss,A,Complex.ofReal_one,Complex.one_cpow,one_mul,
      add_sub_cancel_right,hb]
    ring


theorem edge_path (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (l : ℝ) (p : Columns (n+2)) :
    (edgeLoss n hα ψ l p : ℂ) =
      ∫ u in Ioc (0:ℝ) 1, ∫ r in Ioc (0:ℝ) 1,
        four (fun i σ => loss n hα ψ 0 i σ l) (p,u,r) := by
  have hp (u r : ℝ) : four (fun i σ => loss n hα ψ 0 i σ l) (p,u,r) =
      (edgeLoss n hα ψ l p : ℂ) := by
    simp only [four,loss,lossPhase_zero n α _ _ (p,u,r),lossFactor,edgeLoss,ite_true,one_mul,
      show (2:ℕ) ≠ 1 by decide,ite_false,sub_zero]
    push_cast
    ring_nf
  simp_rw [hp,← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const]
  simp

theorem data_gain (hf : Rates.feasible C n hα ψ) (hx : x ∈ Ioc (0:ℝ) 1)
    (hl : l ∈ Ioo (0:ℝ) 1) :
    Integrable (dataTerm n α ψ (clrtLevel n hα).1 x l) (columnsLaw 0 0) ∧
      (∫ u, gain ψ (clrtLevel n hα).1 x l u) =
       ∫ p, dataTerm n α ψ (clrtLevel n hα).1 x l p ∂columnsLaw 0 0 := by
  let φ := (clrtLevel n hα).1
  have hxi := Ioc_subset_Icc_self hx
  have hi := mixture_J_integrable ψ φ hl hxi
  have hr := reference_integrable n hα ψ φ (z:=l) ⟨hl.1.le,hl.2⟩ hxi
  have hz : (∫ p, (↑(ψ.reject p-φ.reject p):ℂ) *
      J l (colSq p.2) (knownCritical n α (colSq p.2)) 0 x ∂columnsLaw 0 0) = 0 :=
    reference_zero hf (l:ℂ) x
  unfold dataTerm
  simp only [mul_sub,yRef]
  refine ⟨(hi.sub hr).div_const _,?_⟩
  simp only [gain,edgeRatio,ite_eq_right hx.1.ne',← weight_ofReal hl.1,
    ← Complex.ofReal_mul,div_mul_eq_mul_div,integral_complex_ofReal,integral_div]
  rw [Complex.ofReal_div, mixture_identity ψ _ hl hxi,integral_sub hi hr,hz,sub_zero]


theorem raw_loss (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hx : x ∈ Icc (0:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1)
    {g : Columns (n+2) → ℂ} (hg : ∀ p, g p = ∫ u in Ioc (0:ℝ) 1, ∫ r in Ioc (0:ℝ) 1,
      four (fun i σ => loss n hα ψ x i σ l) (p,u,r)) :
    Integrable g (columnsLaw 0 0) ∧
    (∫ p, four (fun i σ => loss n hα ψ x i σ l) p ∂lossBaseLaw (n+2)) =
      ∫ p, g p ∂columnsLaw 0 0 := by
  have hi := four_integrable (f:=fun i σ => loss n hα ψ x i σ l)
    (fun i σ hσ => loss_integrable n hα ψ hx i hσ hl)
  unfold lossBaseLaw at hi ⊢
  have he : (fun p => ∫ u, four (fun i σ => loss n hα ψ x i σ l) (p,u)
      ∂(volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) =ᵐ[columnsLaw 0 0] g := by
    filter_upwards [hi.prod_right_ae] with p hp
    rw [hg p]
    exact integral_prod _ hp
  exact ⟨hi.integral_prod_left.congr he,(integral_prod _ hi).trans (integral_congr_ae he)⟩

/-- Before lag integration the identity holds for every angle,
including zero via the score derivative identity. -/
theorem unlagged (hf : Rates.feasible C n hα ψ) (hx : x ∈ Icc (0:ℝ) 1)
    (hl : l ∈ Ioo (0:ℝ) 1) :
    (∫ u, gain ψ (clrtLevel n hα).1 x l u) +
      (∫ p, four (fun i σ => loss n hα ψ x i σ l) p ∂lossBaseLaw (n+2)) =
    ∫ p, rhs n α ψ (clrtLevel n hα).1 x l p ∂columnsLaw 0 0 := by
  rcases hx.1.eq_or_lt with he|he
  · subst x
    have hh := (raw_loss n hα ψ hx hl (g:=fun p => (edgeLoss n hα ψ l p:ℂ))
      (edge_path n hα ψ l)).2
    rw [hh]
    have hr : rhs n α ψ (clrtLevel n hα).1 0 l =
        fun p => (edgeBoundary n hα ψ l p:ℂ) :=
      funext (fun p => (edgeBoundary_eq n hα ψ l p).symm)
    rw [hr]
    simp only [gain,edgeRatio,ite_true,← weight_ofReal hl.1,← Complex.ofReal_mul,
      integral_complex_ofReal,← Complex.ofReal_add]
    exact congrArg Complex.ofReal (edge_identity hf hl)
  · obtain ⟨hi,hg⟩ := data_gain hf ⟨he,hx.2⟩ hl
    obtain ⟨hj,hl'⟩ := raw_loss n hα ψ hx hl (gap_path n hα ψ ⟨he,hx.2⟩ l)
    rw [hg,hl',← integral_add hi hj]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [dataTerm,gapTerm,rhs,boundarySlope,ite_eq_right he.ne',yRef,yBound]
    ring

end CLRT.ABC.FixedAngle
