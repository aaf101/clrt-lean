module
public import CLRT.PosteriorIdentity
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Pointwise posterior moment bounds with the normalization left explicit (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

private theorem integral_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G H : Ω → ℝ}
    (hi : Integrable F μ) (hj : Integrable G μ) (hk : Integrable H μ)
    (hp : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 ≤ F x * (r*r) + (2*H x)*r + G x) :
    (∫ x, H x ∂μ)^2 ≤ (∫ x, F x ∂μ)*(∫ x, G x ∂μ) := by
  have h (r : ℝ) : 0 ≤ (∫ x, F x ∂μ) * (r*r) + (2*(∫ x, H x ∂μ))*r + ∫ x, G x ∂μ := by
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add' (hi.mul_const _) ((hk.const_mul _).mul_const _),
      ← integral_add ((hi.mul_const _).add ((hk.const_mul _).mul_const _)) hj]
    exact integral_nonneg_of_ae (hp.mono fun _ he => he r)
  have hh := discrim_le_zero h
  unfold discrim at hh; linarith

def mass (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :=
  ∫ u, q b n f u ∂directions k

def energy (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :=
  ∫ u, q b n (gradient f) u ∂directions k

theorem q_nonneg (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :
    0 ≤ q b n f u := mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem energy_int (hn : colSq n = 1) (hl : Lip f A) (j : Fin k) (b : ℝ) :
    Integrable (q b n (gradient f)) (directions k) := by
  have hg := gradient_meas f
  have hm : Measurable (q b n (gradient f)) := by unfold q weight colDot; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable ((4*A)^2 * exp |b|) ?_
  filter_upwards [directions_unit j] with u hu
  rw [Real.norm_of_nonneg (q_nonneg _ _ _ _)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hl.bound hu) 2)
    (weight_le hn hu b) (exp_pos _).le (sq_nonneg _)

theorem Plane.projected (h : Plane n e) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b : ℝ) :
    (b * ∫ u, colDot e u * q b n f u ∂directions k)^2 ≤ 4 * mass b n f * energy b n f := by
  obtain ⟨hc,he⟩ := h.identity hl hm j b
  rw [he,mul_pow]
  have hh := integral_cs (q_int h.axis hl hm j b) (energy_int h.axis hl j b) hc
  unfold mass energy
  rw [mul_assoc,show (2:ℝ)^2 = 4 by norm_num]
  refine mul_le_mul_of_nonneg_left (hh ?_) (by norm_num)
  filter_upwards [directions_unit j] with u hu r
  have hg := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (derivative_bound h hu f)
  rw [sq_abs] at hg
  have hw : 0 ≤ weight b n u := (exp_pos _).le
  unfold q cross gradient
  linarith only [mul_le_mul_of_nonneg_right hg hw,
    mul_nonneg (sq_nonneg (f u*r+derivative f n e u)) hw]

def first (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) (i : Fin k) :=
  ∫ u, u i * q b n f u ∂directions k

theorem first_dot (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b : ℝ) (x : Fin k → ℝ) :
    colDot x (first b n f) = ∫ u, colDot x u * q b n f u ∂directions k := by
  have hi (i : Fin k) : Integrable (fun u => u i * q b n f u) (directions k) := by
    refine (q_int hn hl hm j b).mono
      ((measurable_pi_apply i).aestronglyMeasurable.mul (q_int hn hl hm j b).1) ?_
    filter_upwards [directions_unit j] with u hu
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr (Favor.coordinate_mem hu i))
  unfold colDot first
  simp only [Finset.sum_mul,mul_assoc,integral_finsetSum _
    (fun i _ => (hi i).const_mul (x i)),integral_const_mul]

def tangential (n x : Fin k → ℝ) := x + (-colDot n x) • n

private theorem normalize_tangent (hn : colSq n = 1) (x : Fin k → ℝ)
    (hx : tangential n x ≠ 0) : Plane n (direction (tangential n x)) ∧
    colDot (direction (tangential n x)) x = strength (tangential n x) := by
  let y := tangential n x
  have hy : colDot n y = 0 := by
    rw [show y = x + (-colDot n x) • n from rfl, dot_add,dot_self,hn]
    ring
  have hs : strength y ≠ 0 := mt (strength_zero_iff _).mp hx
  have hd (w : Fin k → ℝ) : colDot w (direction y) = (strength y)⁻¹ * colDot w y := by
    simpa [direction,colDot,strength] using dot_add 0 y w (strength y)⁻¹
  have hp : colDot n (direction y) = 0 := by rw [hd,hy,mul_zero]
  refine ⟨⟨hn,direction_unit hx,hp⟩,?_⟩
  have hz : colDot (direction y) y = colDot (direction y) x := by
    change colDot (direction y) (x + (-colDot n x) • n) = _
    rw [dot_add,dot_flip _ n,hp,mul_zero,add_zero]
  change colDot (direction y) x = strength y
  rw [← hz,dot_flip,hd,dot_self,← strength_sq]
  field_simp

def D (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :=
  strength (tangential n (first b n f)) / mass b n f

/-- Appendix G, `eq:fisher`. Taking the supremum in the rotation inequality,
including zero tangential mean or zero total mass. -/
theorem tangent_bound (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b : ℝ) :
    b^2 * (mass b n f * D b n f ^ 2) ≤ 4 * energy b n f := by
  have he : 0 ≤ energy b n f := integral_nonneg (q_nonneg _ _ _)
  have hp : 0 ≤ mass b n f := integral_nonneg (q_nonneg _ _ _)
  unfold D
  rcases hp.eq_or_lt with hz|hp
  · rw [← hz,zero_mul,mul_zero]; positivity
  by_cases hy : tangential n (first b n f) = 0
  · rw [(strength_zero_iff _).mpr hy,zero_div]
    simpa using (show 0 ≤ 4*energy b n f by positivity)
  obtain ⟨h,hx⟩ := normalize_tangent hn (first b n f) hy
  have hh := h.projected hl hm j b
  rw [← first_dot hn hl hm j b,hx,mul_pow] at hh
  field_simp
  linarith only [hh]

def chordSq (n u : Fin k → ℝ) := colSq (u-n)

theorem chord_bounds (hn : colSq n = 1) (hu : colSq u = 1) :
    chordSq n u ∈ Icc (0:ℝ) 4 := by
  unfold chordSq
  rw [← norm_sq_col, toLp_sub]
  refine ⟨sq_nonneg _,?_⟩
  have he := norm_sub_le (toLp 2 u : Vec k) (toLp 2 n)
  rw [unit_vec hu, unit_vec hn] at he
  nlinarith [norm_nonneg ((toLp 2 u : Vec k)-toLp 2 n)]

def V₂ (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :=
  (∫ u, chordSq n u * q b n f u ∂directions k) / mass b n f

/-- Appendix G, `eq:fisher`. Jensen's inequality for the squared chord. -/
theorem chord_bound (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b : ℝ) :
    mass b n f * V₂ b n f ^ 2 ≤ ∫ u, chordSq n u ^ 2 * q b n f u ∂directions k := by
  have hi := q_int hn hl hm j b
  have h (m : ℕ) : Integrable (fun u => chordSq n u ^ m * q b n f u) (directions k) := by
    have hs : Measurable (fun u => chordSq n u ^ m) := by unfold chordSq colSq; fun_prop
    refine hi.bdd_mul (c := (4:ℝ)^m) hs.aestronglyMeasurable ?_
    filter_upwards [directions_unit j] with u hu
    obtain ⟨hl,hr⟩ := chord_bounds hn hu
    rw [norm_pow,norm_of_nonneg hl]
    exact pow_le_pow_left₀ hl hr m
  have h1 : Integrable (fun u => chordSq n u * q b n f u) (directions k) := by
    simpa only [pow_one] using h 1
  have hh := integral_cs hi (h 2) h1 (ae_of_all _ fun u r => by
    linarith only [mul_nonneg (sq_nonneg (r+chordSq n u)) (q_nonneg b n f u)])
  have hp : 0 ≤ mass b n f := integral_nonneg (q_nonneg _ _ _)
  unfold V₂
  rcases hp.eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    exact integral_nonneg fun u => mul_nonneg (sq_nonneg _) (q_nonneg _ _ _ _)
  unfold mass at *
  field_simp
  linarith only [hh]
end CLRT.Fisher.Posterior
