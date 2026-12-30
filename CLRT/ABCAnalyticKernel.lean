module

public import CLRT.ABCAnalyticFinite
public import CLRT.ABCBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Analytic interpolation of the angular variable of J for `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Metric CLRT.Kummer CLRT.Volterra
namespace CLRT.ABC

/-- `eq:ABC`. Extension in the angular variable. For negative qy the
real square root in J is zero throughout [0,1]. -/
def angularJ (l : ℂ) (q y b : ℝ) (x : ℂ) :=
  Complex.exp (l*((1-x)*q + x*(y+b:ℝ) - ((max (q*y) 0:ℝ)-1:ℂ)*x)/2) *
    Kummer.kernel l (↑(max (q*y) 0:ℝ)) 1 x

theorem angularJ_real (l : ℂ) (q y b : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    angularJ l q y b x = J l q y b x := by
  have he : Real.sqrt (max (q*y) 0 * 1 * x * (1-x)) = Real.sqrt (x*(1-x)*q*y) := by
    rw [mul_one,mul_assoc (x*(1-x)) q y,
      mul_assoc (max (q*y) 0) x,mul_comm (max (q*y) 0)]
    rcases le_total 0 (q*y) with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h,mul_zero,Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) h)]
  rw [angularJ,kernel_real l (show 0 ≤ max (q*y) 0 from le_max_right _ _) zero_le_one hx,AngularMixture.KC,he,J,
    ← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

theorem angularJ_analytic {l x : ℂ → ℂ} {z : ℂ}
    (hl : AnalyticAt ℂ l z) (hx : AnalyticAt ℂ x z) (q y b : ℝ) :
    AnalyticAt ℂ (fun u => angularJ (l u) q y b (x u)) z := by
  unfold angularJ
  refine AnalyticAt.mul ?_ (kernel_analytic _ hl analyticAt_const hx)
  exact ((hl.mul ((((analyticAt_const.sub hx).mul analyticAt_const).add
    (hx.mul analyticAt_const)).sub (analyticAt_const.mul hx))).div_const).cexp

theorem angularJ_continuous {X : Type*} [TopologicalSpace X] {D : Set X}
    {l x : X → ℂ} {q y b : X → ℝ} (hl : ContinuousOn l D)
    (hq : ContinuousOn q D) (hy : ContinuousOn y D) (hb : ContinuousOn b D)
    (hx : ContinuousOn x D) :
    ContinuousOn (fun z => angularJ (l z) (q z) (y z) (b z) (x z)) D := by
  unfold angularJ
  refine ContinuousOn.mul ?_ (kernel_continuousOn hl ?_ continuousOn_const hx)
  · fun_prop
  · fun_prop

/-- The angular finite part at a given offset in the mixture of `eq:ABC`. -/
def innerJ (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (z : ℂ) (ξ q y b v : ℝ) :=
  finitePart (s z) v (fun x => A s w z ξ x * J (z-ξ) q y b x)

def factorJ (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (z : ℂ) (ξ q y b : ℝ) (x : ℂ) :=
  amplitude (s z) (fun m => w z m ξ) x * angularJ (z-ξ) q y b x

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L d ν v R ε : ℝ}

theorem innerJ_eq (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (z : ℂ)
    (ξ q y b : ℝ) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    innerJ s w z ξ q y b v = finitePart (s z) v (fun x => factorJ s w z ξ q y b x) := by
  have hv' := amplitude_radius hv he
  have h0 := angularJ_real (z-ξ) q y b (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  simp only [innerJ,A,factorJ,finitePart,h0]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hv.le]
  intro x hx
  simp only [angularJ_real (z-ξ) q y b (show x ∈ Icc (0:ℝ) 1 from
    ⟨hx.1,hx.2.trans hv'.le⟩)]

theorem factorJ_continuous {X : Type*} [TopologicalSpace X] {D : Set X}
    {z : X → ℂ} {ξ q y b : X → ℝ} (h : Branch V s c L)
    (hw : Solution V F s w c d ν ε) (hR : 0 < R) (he : R*(1+Real.exp ε) < 1)
    (hV : MapsTo z D V) (hI : MapsTo ξ D (Icc 0 d))
    (hz : ContinuousOn z D) (hξ : ContinuousOn ξ D) (hq : ContinuousOn q D)
    (hy : ContinuousOn y D) (hb : ContinuousOn b D) :
    ContinuousOn (Function.uncurry (fun u => factorJ s w (z u) (ξ u) (q u) (y u) (b u)))
      (D ×ˢ closedBall (0:ℂ) R) := by
  obtain ⟨B,hB,hg⟩ := hw.growth
  have hp : MapsTo Prod.fst (D ×ˢ closedBall (0:ℂ) R) D := fun _ hx => hx.1
  have hz' := hz.comp continuousOn_fst hp
  have hξ' := hξ.comp continuousOn_fst hp
  have ha := amplitude_continuousOn (s := fun p : X × ℂ => s (z p.1))
    (x := Prod.snd) (w := fun p m => w (z p.1) m (ξ p.1))
    (U := D ×ˢ closedBall (0:ℂ) R) hR he hB.le
    (fun _ hx => (h.small _ (hV hx.1)).le)
    (fun _ hx m => hg _ (hV hx.1) m _ (hI hx.1)) (fun _ hx => hx.2)
    (h.analytic.continuousOn.comp hz' (fun _ hx => hV hx.1))
    (fun m => (hw.weight_joint h.opened m).comp (hz'.prodMk hξ')
      (fun _ hx => ⟨hV hx.1,hI hx.1⟩)) continuousOn_snd
  exact ha.mul (angularJ_continuous (hz'.sub (Complex.continuous_ofReal.comp_continuousOn hξ'))
    (hq.comp continuousOn_fst hp) (hy.comp continuousOn_fst hp)
    (hb.comp continuousOn_fst hp) continuousOn_snd)

theorem factorJ_analytic (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hR : 0 < R) (he : R*(1+Real.exp ε) < 1)
    {z : ℂ} {ξ : ℝ} (hz : z ∈ V) (hξ : ξ ∈ Icc 0 d) (q y b : ℝ) :
    AnalyticOnNhd ℂ (factorJ s w z ξ q y b) (closedBall (0:ℂ) R) := by
  obtain ⟨B,hB,hg⟩ := hw.growth
  obtain ⟨K,_,hk⟩ := amplitude_bound ε R B hR he hB.le
  intro x hx
  exact ((hk _ _ (h.small _ hz).le (fun m => hg _ hz m _ hξ)).1 x hx).mul
    (angularJ_analytic analyticAt_const analyticAt_id q y b)

private theorem scale_factor (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    {ξ x : ℝ} (hξ : ξ ∈ Icc 0 d) (hx : x ∈ Icc 0 v) (q y b : ℝ) :
    AnalyticOnNhd ℂ (fun z => factorJ s w z ξ q y b x) V := by
  intro z hz
  exact (A_analytic h hw hv he hξ hx z hz).mul
    (angularJ_analytic (analyticAt_id.sub analyticAt_const) analyticAt_const q y b)

private theorem branch_ne (h : Branch V s c L) {z : ℂ} (hz : z ∈ V) : s z ≠ 0 := by
  have hs := (h.strip z hz).2
  intro he
  simp [he] at hs

/-- `eq:ABC`. Holomorphy in the mixing scale survives the angular finite
part, including the scale-dependent exponent of the singular power. -/
theorem innerJ_analytic (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    {ξ : ℝ} (hξ : ξ ∈ Icc 0 d) (q y b : ℝ) :
    AnalyticOnNhd ℂ (fun z => innerJ s w z ξ q y b v) V := by
  have hp : 0 < 1+Real.exp ε := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀ hp).mpr he)
  have he' := (lt_div_iff₀ hp).mp hr'
  simp_rw [innerJ_eq _ _ _ _ _ _ _ hv he]
  refine finite_analytic (f := fun z => factorJ s w z ξ q y b) hv hr h.opened h.analytic
    (fun _ hz => (h.strip _ hz).1) (fun _ hz => branch_ne h hz) ?_
    (fun _ hz => factorJ_analytic h hw (hv.trans hr) he' hz hξ q y b)
    (fun _ hx => scale_factor h hw hv he hξ hx q y b)
  exact factorJ_continuous (z := id) (ξ := fun _ => ξ) h hw (hv.trans hr) he'
    (mapsTo_id _) (fun _ _ => hξ) continuousOn_id continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const

/-- `eq:ABC`. Joint continuity on compact sets of scales, offsets and data. -/
theorem innerJ_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {D : Set X} {z : X → ℂ} {ξ q y b : X → ℝ} (h : Branch V s c L)
    (hw : Solution V F s w c d ν ε) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hD : IsCompact D) (hV : MapsTo z D V) (hI : MapsTo ξ D (Icc 0 d))
    (hz : ContinuousOn z D) (hξ : ContinuousOn ξ D) (hq : ContinuousOn q D)
    (hy : ContinuousOn y D) (hb : ContinuousOn b D) :
    ContinuousOn (fun u => innerJ s w (z u) (ξ u) (q u) (y u) (b u) v) D := by
  have hp : 0 < 1+Real.exp ε := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀ hp).mpr he)
  have he' := (lt_div_iff₀ hp).mp hr'
  simp_rw [innerJ_eq _ _ _ _ _ _ _ hv he]
  exact finite_continuousOn (f := fun u => factorJ s w (z u) (ξ u) (q u) (y u) (b u))
    hv hr hD (h.analytic.continuousOn.comp hz hV) (fun _ hu => (h.strip _ (hV hu)).1)
    (fun _ hu => branch_ne h (hV hu))
    (factorJ_continuous h hw (hv.trans hr) he' hV hI hz hξ hq hy hb)
    (fun _ hu => factorJ_analytic h hw (hv.trans hr) he' (hV hu) (hI hu) _ _ _)

end CLRT.ABC
