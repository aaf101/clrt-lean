module

public import CLRT.PlugWhiten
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

def hi (K : Mat) := gramPlus K.1 K.2.2 K.2.1
def lo (K : Mat) := gramMinus K.1 K.2.2 K.2.1

theorem roots_sum (K : Mat) : hi K + lo K = K.1 + K.2.2 := by
  unfold hi lo gramMinus; ring

theorem roots_det (K : Mat) : hi K * lo K = det K := by
  have h := Real.sq_sqrt (show 0 ≤ (K.1-K.2.2)^2 + 4*K.2.1^2 by positivity)
  unfold hi lo gramMinus gramPlus det
  linarith only [h]

theorem roots_order (K : Mat) : lo K ≤ hi K := by
  unfold lo hi gramMinus gramPlus
  linarith only [sqrt_nonneg ((K.1-K.2.2)^2 + 4*K.2.1^2)]

theorem diag_order (K : Mat) : lo K ≤ K.1 ∧ K.1 ≤ hi K := by
  have h := gram_rayleigh_le K.1 K.2.2 K.2.1 1 0 (by norm_num)
  have g := gram_rayleigh_le K.1 K.2.2 K.2.1 0 1 (by norm_num)
  unfold hi lo gramMinus
  constructor <;> linarith only [h,g]

theorem pd_roots : K ∈ pd ↔ 0 < lo K := by
  have h := diag_order K
  have d := roots_det K
  constructor
  · intro hk
    have hp := hk.1.trans_le h.2
    exact pos_of_mul_pos_right (d.symm ▸ hk.2) hp.le
  · intro hk
    exact ⟨hk.trans_le h.1,d ▸ mul_pos (hk.trans_le (roots_order K)) hk⟩

theorem complement_lo (K : Mat) : lo (Id2-K) = 1-hi K := by
  simp only [hi,lo,gramMinus,gramPlus,Id2,Prod.fst_sub,Prod.snd_sub]
  rw [show (1-K.1-(1-K.2.2))^2+4*(0-K.2.1)^2 = (K.1-K.2.2)^2+4*K.2.1^2 by ring]
  ring

theorem domain_roots : K ∈ domain ↔ 0 < lo K ∧ hi K < 1 := by
  change K ∈ pd ∧ Id2-K ∈ pd ↔ _
  rw [pd_roots,pd_roots,complement_lo,sub_pos]

theorem transport_smul (x z y a : ℝ) (K : Mat) :
    transport x z y (a • K) = a • transport x z y K := by
  simp only [transport,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> [ring;constructor <;> ring]

theorem pencil (hS : S ∈ pd) (b x : ℝ) (hK : K = project A S) :
    det (b • A - x • (S-A)) = det S * det (b • K - x • (Id2-K)) := by
  have he : expand S K = A := hK.symm ▸ expand_project hS A
  have hd : ∀ (T V : Mat), expand S (T-V) = expand S T - expand S V :=
    fun _ _ => transport_sub _ _ _ _ _
  have hm : ∀ (c : ℝ) (T : Mat), expand S (c • T) = c • expand S T :=
    fun _ _ => transport_smul _ _ _ _ _
  rw [← det_expand hS,hd,hm,hm,hd,he,expand_Id2 hS]

theorem pencil_root (K : Mat) (hk : hi K < 1) (b x : ℝ) :
    det (b • K - x • (Id2-K)) = 0 ↔
      x = spectral b (hi K) ∨ x = spectral b (lo K) := by
  rw [← generalized_eigenvalues K.1 K.2.1 K.2.2 _ _ b x hk
    ((roots_order K).trans_lt hk) (roots_sum K).symm (roots_det K).symm]
  simp only [det,Id2,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  rw [show b*K.2.1 - x*(0-K.2.1) = (b+x)*K.2.1 by ring]

theorem ordinary_root (A : Mat) (x : ℝ) :
    det (A - x • Id2) = 0 ↔ x = hi A ∨ x = lo A := by
  have he : det (A - x • Id2) = (x-hi A)*(x-lo A) := by
    simp only [det,Id2,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    have hd := roots_det A
    unfold det at hd
    linarith only [hd,congrArg (fun w => x * w) (roots_sum A)]
  rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem project_top (hS : S ∈ pd) (hK : K = project A S) : K.1 = A.1 / S.1 := by
  have he := congrArg Prod.fst (expand_project hS A)
  simp only [expand,transport,factor,Real.sq_sqrt (le_of_lt hS.1)] at he
  rw [eq_div_iff hS.1.ne',mul_comm,hK,he]

theorem project_hi (hS : S ∈ pd) (hK : K = project A S) (hB : S-A ∈ pd) : hi K < 1 := by
  have he : expand S K = A := hK.symm ▸ expand_project hS A
  have hm : Id2 - K ∈ pd := by
    rw [←expand_pd hS,show expand S (Id2-K) = expand S Id2 - expand S K from
      transport_sub _ _ _ _ _,expand_Id2 hS,he]
    exact hB
  rwa [pd_roots,complement_lo,sub_pos] at hm

theorem spectral_roots (hb : 0 < b) (hS : S ∈ pd) (he : S-A = b • Id2)
    (hK : K = project A S) :
    hi A = spectral b (hi K) ∧ lo A = spectral b (lo K) := by
  have hB : S-A ∈ pd := by
    rw [he]
    simp [pd,det,Id2,hb]
  have hk := project_hi hS hK hB
  have hr (x : ℝ) : x = hi A ∨ x = lo A ↔
      x = spectral b (hi K) ∨ x = spectral b (lo K) := by
    have hd (T : Mat) : det (b • T) = b^2 * det T := by
      simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [← ordinary_root,←pencil_root K hk]
    conv => rhs; rw [← mul_eq_zero_iff_left hS.2.ne',← pencil hS b x hK,
      he,smul_comm x b,←smul_sub,hd,mul_eq_zero_iff_left (pow_ne_zero 2 hb.ne')]
  have ho := (spectral_strict hb).monotoneOn
    (show lo K ∈ Iio 1 from (roots_order K).trans_lt hk) (show hi K ∈ Iio 1 from hk) (roots_order K)
  have hl := roots_order A
  have hl' := (hr (lo A)).mp (Or.inr rfl)
  have hu' := (hr (hi A)).mp (Or.inl rfl)
  have hi' := (hr _).mpr (Or.inl rfl)
  have hj' := (hr _).mpr (Or.inr rfl)
  constructor
  · exact le_antisymm (hu'.elim le_of_eq fun h => h.trans_le ho)
      (hi'.elim le_of_eq fun h => h.trans_le hl)
  · exact le_antisymm (hj'.elim (fun h => hl.trans_eq h.symm) fun h => h.symm.le)
      (hl'.elim (fun h => ho.trans_eq h.symm) fun h => h.symm.le)

def score (b : ℝ) (K : Mat) := spectral b K.1 - spectral b (lo K)

def nuisance (b : ℝ) (K : Mat) := spectral b (hi K) - score b K

theorem white_scores (hb : 0 < b) (hS : S ∈ pd) (he : S-A = b • Id2)
    (hK : K = project A S) :
    lrStatistic A.1 A.2.2 A.2.1 = score b K ∧ A.2.2 = nuisance b K := by
  have htop := project_top hS hK
  have h₁ : S.1 - A.1 = b := by simpa [Id2] using congrArg Prod.fst he
  have hK' : 1-K.1 = b/S.1 := by
    rw [htop,← h₁]
    have hs := hS.1
    field_simp
  have hp : spectral b K.1 = A.1 := by
    rw [spectral,hK',htop]
    have hs := hS.1
    field_simp
  obtain ⟨hl,hu⟩ := spectral_roots hb hS he hK
  change hi A - A.2.2 = _ ∧ _
  rw [score,nuisance,score,hp,←hu,←hl]
  constructor <;> linarith only [roots_sum A]

/-- `sec:gram`. Both plug-in statistics from the same projected Gram
matrix, including collinear fitted columns. -/
theorem plugin_scores (hm : 0 < m) (p : Columns k × Columns m) (hr : scatter p.2 ∈ pd) :
    let q := PlugSize.plugin p
    lrStatistic (colSq q.1) (colSq q.2) (colDot q.1 q.2) = score m (gram p) ∧
      colSq q.2 = nuisance m (gram p) := by
  have hb : 0 < (m:ℝ) := by exact_mod_cast hm
  have hB : (m:ℝ) • Id2 ∈ pd := by simp [pd,det,Id2,hb]
  exact white_scores hb (total_pd (PlugSize.plugin p) hB) (add_sub_cancel_left _ _)
    (plugin_gram hm p hr)

end CLRT.Plug
