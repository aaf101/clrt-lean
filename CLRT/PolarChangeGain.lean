module

public import CLRT.PolarChangeRule
public import CLRT.Shift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

variable {f : ℝ → ℝ → ℝ} {ε L : ℝ}

def cGain (n : ℕ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ε L a : ℝ) (u T : Fin (n+2) → ℝ) :=
  ∫ S, change n α f ε L (S,T) ∂gaussian (a • u)

theorem cGain_small (n : ℕ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ε L a : ℝ)
    (u T : Fin (n+2) → ℝ) (ht : sqrt (colSq T) < L) :
    cGain n α f ε L a u T = 0 := by
  simp [cGain,change,ht.not_ge]

theorem cGain_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable (Function.uncurry f)) (ε L a : ℝ) (u m : Fin (n+2) → ℝ) :
    Integrable (cGain n α f ε L a u) (gaussian m) := by
  have hi : Integrable (change n α f ε L) (columnsLaw (a • u) m) :=
    Integrable.of_bound (change_measurable n hα hf ε L).aestronglyMeasurable 1
      (ae_of_all _ fun p => (norm_eq_abs _).trans_le (change_abs _ _ _ _ _ p))
  exact hi.integral_prod_right

theorem cGain_integral (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable (Function.uncurry f)) (ε L a : ℝ) (u m : Fin (n+2) → ℝ) :
    (∫ T, cGain n α f ε L a u T ∂gaussian m) = Rates.gain (columnsLaw (a • u) m)
      (dirRule n hα f hf ε L) (clrtLevel n hα).1 := by
  have hi : Integrable (change n α f ε L) (columnsLaw (a • u) m) :=
    Integrable.of_bound (change_measurable n hα hf ε L).aestronglyMeasurable 1
      (ae_of_all _ fun p => (norm_eq_abs _).trans_le (change_abs _ _ _ _ _ p))
  rw [Rates.gain,← integral_sub ((dirRule n hα f hf ε L).integrable _)
    ((clrtLevel n hα).1.integrable _)]
  simp only [change_eq]
  exact (integral_prod_symm _ hi).symm

private theorem cosh_shift {g : (Fin k → ℝ) → ℝ} (hg : Measurable g)
    (hb : ∀ S, |g S| ≤ 1) (he : ∀ S, g (-S) = g S)
    (a : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1) :
    Integrable (fun S => g S * cosh (a*colDot u S)) (gaussian 0) ∧
      exp (a^2/2) * (∫ S, g S ∂gaussian (a • u)) =
        ∫ S, g S * cosh (a*colDot u S) ∂gaussian 0 := by
  let G := fun b S => g S * exp (b*colDot u S)
  have hm (b : ℝ) : Measurable (G b) := by unfold G colDot; fun_prop
  have hi (b : ℝ) : Integrable (G b) (gaussian 0) := by
    have hd : Integrable (fun S => exp (b * colDot u S)) (gaussian 0) := by
      simpa only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using
        integrable_exp_dot (b • u)
    exact hd.bdd_mul (c := 1) hg.aestronglyMeasurable
      (ae_of_all _ fun S => (norm_eq_abs _).trans_le (hb S))
  have h₁ : (∫ S, G a S ∂gaussian 0) = ∫ S, G (-a) S ∂gaussian 0 := by
    have h := integral_map_of_stronglyMeasurable (μ := gaussian 0) (neg_pres k).measurable
      (hm a).stronglyMeasurable
    rw [(neg_pres k).map_eq] at h
    refine h.trans (integral_congr_ae (ae_of_all _ fun S => ?_))
    simp [G,colDot,he]
  have hc (S : Fin k → ℝ) : g S * cosh (a*colDot u S) = (G a S + G (-a) S)/2 := by
    simp only [G,cosh_eq,neg_mul,← mul_div_assoc,mul_add]
  constructor
  · exact (((hi a).add (hi (-a))).div_const 2).congr (ae_of_all _ fun S => (hc S).symm)
  · rw [column_tilt _ hg,colSq_smul,hu,mul_one,← mul_assoc,← exp_add,
      show a^2/2 + -(a^2)/2 = 0 by ring,exp_zero,one_mul]
    simp_rw [hc]
    rw [integral_div,integral_add (hi a) (hi (-a)),← h₁,← two_mul,
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [G,colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

/-- Alternative likelihood for the pair of signs of S, omitting the
constant exp(-a²/2). -/
def axialWeight (a d x z y : ℝ) := cosh (a * (sqrt y * x + sqrt d * z))

def patch (Y δ a d x z : ℝ) :=
  ∫ y, signed Y δ y * axialWeight a d x z y ∂chiSqLaw 1

def localChange (n : ℕ) (α ε t a x : ℝ) (w m : Fin (n+1) → ℝ)
    (p : (Fin (n+1) → ℝ) × ℝ) :=
  if p.2 ∈ Icc (1:ℝ) 2 then
    patch (threshold n α t p.2) (ε/t * colDot w p.1) a p.2 x (colDot m p.1)
  else 0

/-- `sec:angular`. Exact conditional power change after averaging over
the two signs of S, rotating the unit line N into a coordinate axis,
and introducing independent transverse radius and direction. -/
theorem cGain_formula (hα : α ∈ Ioo (0:ℝ) 1) (hf : Measurable (Function.uncurry f))
    (ε : ℝ) (hL : 2 ≤ L) (ht : L ≤ t)
    (a : ℝ) {N u : Fin (n+2) → ℝ} (hN : colSq N = 1) (hu : colSq u = 1)
    {H : Frame n} (hH : rotate H (axis n) = N) :
    let P := localChange n α ε t a (colDot N u) (tailIn H (field n (f t) N)) (tailIn H u)
    Integrable P ((directions (n+1)).prod (chiSqLaw (n+1))) ∧
      exp (a^2/2) * cGain n α f ε L a u (t • N) =
        ∫ d, ∫ v, P (v,d) ∂directions (n+1) ∂chiSqLaw (n+1) := by
  intro P
  let g := fun S => change n α f ε L (S,t • N)
  let G := fun S => g S * cosh (a*colDot u S)
  have hg : Measurable g :=
    (change_measurable n hα hf ε L).comp (measurable_id.prodMk measurable_const)
  have he : ∀ S, g (-S) = g S := fun S => change_even _ _ _ _ _ _ _
  obtain ⟨hi,htilt⟩ := cosh_shift hg (fun S => change_abs _ _ _ _ _ _) he a u hu
  have hG : Measurable G := hg.mul (by unfold colDot; fun_prop)
  have he' (S : Fin (n+2) → ℝ) : G (-S) = G S := by
    simp [G,he,colDot]
  let m := fun p : (Fin (n+1) → ℝ) × ℝ =>
    ∫ y, G (build H y p.1 p.2) ∂chiSqLaw 1
  obtain ⟨hi',heq⟩ := even_integral H hG hi he'
  have hpos : ∀ᵐ y ∂chiSqLaw 1, 0 < y := by
    have hh : ∀ᵐ y ∂chiSqLaw 1, y ≠ 0 := by rw [ae_iff]; simp
    exact ((chiSqLaw_nonneg 1).and hh).mono fun y hy => hy.1.lt_of_ne hy.2.symm
  have hP : m =ᵐ[(directions (n+1)).prod (chiSqLaw (n+1))] P := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (directions_unit (0:Fin (n+1))),
      Measure.quasiMeasurePreserving_snd.ae (chiSqLaw_nonneg (n+1))] with p hv hd
    simp only [m,P,localChange]
    split
    · rename_i hp
      apply integral_congr_ae
      filter_upwards [hpos] with y hy
      simp only [G,g,change_build hH hN α f ε hL ht hy p.1 hv hd,hp,ite_true,
        axialWeight,build_dot hH]
    · rename_i hp
      apply integral_eq_zero_of_ae
      filter_upwards [hpos] with y hy
      simp only [G,g,change_build hH hN α f ε hL ht hy p.1 hv hd,hp,ite_false,zero_mul,Pi.zero_apply]
  have hiP := hi'.congr hP
  exact ⟨hiP,htilt.trans (heq.trans ((integral_prod_symm m hi').symm.trans
    ((integral_congr_ae hP).trans (integral_prod_symm P hiP))))⟩

end CLRT.Favor

