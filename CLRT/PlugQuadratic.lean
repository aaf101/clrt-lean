module

public import CLRT.PlugResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

variable {N : ℕ} {d c t w γ : ℝ} {P : Pair N}

theorem quad_add (A B : Mat) (x y : ℝ) :
    quad (A+B) x y = quad A x y + quad B x y := by
  simp only [quad,Prod.fst_add,Prod.snd_add]; ring

theorem quad_shift {t : ℝ} (j : Fin k) (d : ℝ) (h : quad K x y = (x^2+y^2) * P.lin t) :
    (∫ E, sphereF j (quad (K+E) x y) ∂noise d) = noisyF P d j (x^2+y^2) t := by
  by_cases hz : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    simp [hx,hy,noisyF,quad]
  let r := √(x^2+y^2)
  have hr : r^2 = x^2+y^2 := sq_sqrt (by positivity)
  have hn : r ≠ 0 := fun he => hz (by rw [←hr,he]; norm_num)
  have hu : (x/r)^2+(y/r)^2 = 1 := by rw [div_pow,div_pow,←add_div,hr,div_self hz]
  let g := fun E : Mat => sphereF j ((x^2+y^2) * (P.lin t + E.1))
  have hm : Measurable g := by
    have := sphereF_measurable j
    unfold g; fun_prop
  change _ = ∫ E, g E ∂noise d
  conv => rhs; rw [←spin_noise hu d,integral_map_of_stronglyMeasurable
    (spin_measurable _ _) hm.stronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  have he : quad E x y = (x^2+y^2) * (spin (x/r) (y/r) E).1 := by
    rw [← hr]
    simp only [spin,quad]
    field_simp
  dsimp only
  rw [quad_add,h,he,←mul_add]

theorem plus_noise (P : Pair N) (j : Fin k) (x y t d : ℝ) :
    (∫ E, sphereF j (quad (P.plus t+E) x y) ∂noise d) = noisyF P d j (x^2+y^2) t :=
  quad_shift j d (by simp [quad,Pair.plus,Id2]; ring)

private theorem cross (P : Pair N) (x y : ℝ) (hw : 0 < x^2+y^2) :
    let w := x^2+y^2
    let s := x^2/w
    w * (√(P.r*s) * √((1-P.r)*(1-s))) = √(P.r*(1-P.r)) * |x*y| := by
  intro w s
  have hw' : 0 < w := hw
  have hr := P.r_pos
  have hp := sub_pos.mpr P.r_lt
  have ht : 1-s = y^2/w := by
    unfold s; field_simp; unfold w; ring
  rw [ht]
  have hs : 0 ≤ s := div_nonneg (sq_nonneg _) hw'.le
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    sq_sqrt (by positivity),sq_abs]
  unfold s
  field_simp

private theorem pair_terms (P : Pair N) (x y : ℝ) :
    let w := x^2+y^2
    let s := x^2/w
    let M := P.lin P.r * x^2 + P.lin (1-P.r) * y^2
    let T := 2*(P.high-P.low)*√(P.r*(1-P.r))*|x*y|
    w*P.lin (hPlus P.r s) = M+T ∧ w*P.lin (hMinus P.r s) = M-T := by
  intro w s M T
  have hw : 0 ≤ w := by unfold w; positivity
  rcases hw.eq_or_lt with h|h
  · have hx : x = 0 := by unfold w at h; nlinarith [sq_nonneg y]
    have hy : y = 0 := by unfold w at h; nlinarith [sq_nonneg x]
    simp [M,T,w,hx,hy]
  have hs : 0 ≤ s := div_nonneg (sq_nonneg _) h.le
  have hs' : s ≤ 1 := (div_le_one h).mpr (le_add_of_nonneg_right (sq_nonneg _))
  let H := √(P.r*s)
  let D := √((1-P.r)*(1-s))
  have hh : w * H^2 = P.r*x^2 := by
    rw [show H^2 = P.r*s from sq_sqrt (mul_nonneg P.r_pos.le hs)]
    unfold s; field_simp
  have hd : w * D^2 = (1-P.r)*y^2 := by
    rw [show D^2 = (1-P.r)*(1-s) from sq_sqrt
      (mul_nonneg (sub_nonneg.mpr P.r_lt.le) (sub_nonneg.mpr hs'))]
    unfold s; field_simp
    rw [show w = x^2+y^2 from rfl]; ring
  have he : w*(H*D) = √(P.r*(1-P.r))*|x*y| := cross P x y h
  have eq : w * (H+D)^2 = P.r*x^2+(1-P.r)*y^2+2*√(P.r*(1-P.r))*|x*y| := by
    linarith only [hh,hd,he]
  have eq' : w * (H-D)^2 = P.r*x^2+(1-P.r)*y^2-2*√(P.r*(1-P.r))*|x*y| := by
    linarith only [hh,hd,he]
  change w * P.lin ((H+D)^2) = M+T ∧ w * P.lin ((H-D)^2) = M-T
  unfold M T Pair.lin
  constructor
  · rw [mul_add,mul_left_comm w (P.high-P.low),eq]
    unfold w; ring
  · rw [mul_add,mul_left_comm w (P.high-P.low),eq']
    unfold w; ring

theorem minus_noise (P : Pair N) (j : Fin k) (x y d : ℝ) :
    ((∫ E, sphereF j (quad (P.minus true+E) x y) ∂noise d) +
      (∫ E, sphereF j (quad (P.minus false+E) x y) ∂noise d))/2 =
      angularAverage (noisyF P d j (x^2+y^2)) P.r (x^2/(x^2+y^2)) := by
  have hp := (pair_terms P x y).1
  have hm := (pair_terms P x y).2
  unfold angularAverage
  rcases le_total 0 (x*y) with h|h
  · rw [abs_of_nonneg h] at hp hm
    congr 1
    exact congrArg₂ (· + ·) (quad_shift j d (by rw [hp]; simp [quad,Pair.minus]; ring))
      (quad_shift j d (by rw [hm]; simp [quad,Pair.minus]; ring))
  · rw [abs_of_nonpos h] at hp hm
    conv => rhs; rw [add_comm]
    congr 1
    exact congrArg₂ (· + ·) (quad_shift j d (by rw [hm]; simp [quad,Pair.minus]; ring))
      (quad_shift j d (by rw [hp]; simp [quad,Pair.minus]; ring))

theorem shift_flag (P : Pair N) (d : ℝ) (j : Fin k) (a b : ℝ) (q : Mat) :
    shiftDiff P d (flag j a b q) = angularDiff N P.r a b (noisyF P d j) q := by
  unfold shiftDiff flag angularDiff
  simp only [plus_noise,minus_noise]
  rfl

theorem flag_cont (j : Fin k) (a b : ℝ) (q : Mat) : Continuous (flag j a b q) := by
  have h := Favor.transform_cont j
  unfold flag quad; fun_prop

end CLRT.Plug
