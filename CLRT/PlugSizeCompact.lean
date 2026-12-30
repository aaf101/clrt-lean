module

public import CLRT.PlugSizeBound
public import CLRT.Estimated
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compactifying first-stage length in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

abbrev Length := ↥(Icc (0:ℝ) 1)

def length (x : Length) := x.val / (1 - x.val)

def compactify (m : ℕ) (u : Fin (n+1) → ℝ) (p : Index) (x : Length) :=
  if x.val = 1 then Ftail 1 m (star p)
  else rejection n m p.2 (length x • u)

variable {u : Fin (n+1) → ℝ}

private theorem length_infinity {p : Index} {x : Length} (hx : x.val = 1) :
    Tendsto (fun q : Index × Length => length q.2)
      (𝓝[{q | q.2.val ≠ 1}] (p,x)) atTop := by
  let l := 𝓝[{q : Index × Length | q.2.val ≠ 1}] (p,x)
  have hh : Tendsto (fun q => q.2.val) l (𝓝 1) := by
    have hz : Tendsto (fun q => q.2.val) l (𝓝 x.val) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_subtypeVal.comp continuous_snd).tendsto _)
    simpa only [hx] using hz
  have ht : Tendsto (fun q => 1-q.2.val) l (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh.const_sub 1,?_⟩
    have ha : ∀ᶠ q in l, q.2.val ≠ 1 := self_mem_nhdsWithin
    exact ha.mono (fun q h => sub_pos.mpr (q.2.property.2.lt_of_ne h))
  simp only [length,div_eq_mul_inv]
  exact hh.pos_mul_atTop zero_lt_one ht.inv_tendsto_nhdsGT_zero

theorem compact_cont (m : ℕ) (hu : colSq u = 1) :
    Continuous (fun q : Index × Length => compactify (m+2) u q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,x⟩
  have hp : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuous_fst.continuousAt
  have ht : Tendsto (fun q : Index × Length => q.2.val) (𝓝 (p,x)) (𝓝 x.val) :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt
  unfold ContinuousAt
  dsimp only
  by_cases hx : x.val = 1
  · rw [compactify,ite_eq_left hx]
    have hi := ((Ftail_continuous 0 (m+1)).comp star_cont).tendsto p
    exact Tendsto.if (p:=fun q : Index × Length => q.2.val = 1)
      ((hi.comp hp).mono_left inf_le_left)
      (strong_limit m hu (hp.mono_left inf_le_left) (length_infinity hx))
  rw [compactify,ite_eq_right hx]
  have hb : Tendsto (fun q : Index × Length => length q.2) (𝓝 (p,x)) (𝓝 (length x)) :=
    ht.div (ht.const_sub 1) (sub_ne_zero.mpr (Ne.symm hx))
  refine (finite_limit m hp (hb.smul (tendsto_const_nhds (x:=u)))).congr' ?_
  filter_upwards [ht.eventually_ne hx] with q hq
  exact (ite_eq_right hq).symm

theorem compact_strict (m : ℕ) (u : Fin (n+1) → ℝ) (x : Length) :
    StrictMono (fun p : Index => compactify (m+2) u p x) := by
  intro p q hpq
  unfold compactify
  split
  · exact Ftail_strictAnti 0 (m+1) (star_pos q).le (star_pos p).le (star_strict hpq)
  · exact rejection_strict m _ hpq

theorem compact_bound (m : ℕ) (hu : colSq u = 1) (p : Index) (x : Length) :
    compactify (m+2) u p x ≤ Ftail (n+1) (m+2) (star p/((n:ℝ)+1)) := by
  unfold compactify
  split
  · have he := strong_limit m hu (tendsto_const_nhds (x:=p)) tendsto_id
    exact le_of_tendsto he (Eventually.of_forall fun _ => rejection_bound _ _ _ _)
  · exact rejection_bound _ _ _ _

theorem compact_realizes (m : ℕ) (hu : colSq u = 1) (p : Index) (v : Fin (n+1) → ℝ) :
    ∃ x : Length, compactify m u p x = rejection n m p.2 v := by
  let b := √(colSq v)
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb' : b/(1+b) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let x : Length := ⟨b/(1+b), by positivity,hb'.le⟩
  have he : length x = b := by
    change b/(1+b)/(1-b/(1+b)) = b
    have hd : 0 < 1-b/(1+b) := sub_pos.mpr hb'
    rw [div_eq_iff hd.ne']
    field_simp;ring
  refine ⟨x,?_⟩
  rw [compactify,ite_eq_right (show x.val ≠ 1 from hb'.ne),he]
  apply rejection_rotate m p
  rw [colSq_smul,hu,mul_one]
  exact sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end CLRT.PlugSize
