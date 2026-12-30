module

public import CLRT.ABCLagDefs
public import CLRT.ABCDiff

/-! The four lag-integrated terms of the conditional loss in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

/-- The three coordinates are angle, position along the boundary gap
and position in the integral representation of sinh divided by its argument. -/
def angleLaw (v : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioc 0 v)).prod
    ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))

instance (v : ℝ) : IsFiniteMeasure (angleLaw v) := by
  unfold angleLaw
  infer_instance

/-- The null law and the three integration coordinates. -/
def lossLaw (k : ℕ) (v : ℝ) :=
  (columnsLaw (k := k) 0 0).prod (angleLaw v)

instance (k : ℕ) (v : ℝ) : IsFiniteMeasure (lossLaw k v) := by
  unfold lossLaw
  infer_instance

/-- Parametrization of the interval between the observed and boundary values. -/
def yPath (n : ℕ) (α : ℝ) (p : Columns (n+2)) (t : ℝ) :=
  min (yStat p) (yBound n α p) + t * |yBound n α p - yStat p|

def pathPhase (n : ℕ) (α : ℝ) (p : Columns (n+2)) (t x r : ℝ) :=
  phase (colSq p.2) (yPath n α p t) (dStat p) x r

/-- The first kernel uses the endpoint. The second integrates over both signed paths. -/
def lossPhase (n : ℕ) (α : ℝ) (i : ℕ) (σ : ℝ) (p : Columns (n+2) × ℝ × ℝ × ℝ) :=
  pathPhase n α p.1 p.2.2.1 p.2.1 (if i = 1 then σ else σ * p.2.2.2)

def lossFactor (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (i : ℕ) (p : Columns (n+2) × ℝ × ℝ × ℝ) :=
  |ψ.reject p.1 - (clrtLevel n hα).1.reject p.1| * |yBound n α p.1 - yStat p.1| / 4 *
    (if i = 1 then 1 else (1-p.2.1)*colSq p.1.2)

/-- A single summand after the lag integral. -/
def lossTerm (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν D : ℝ) (z : ℂ) (i : ℕ) (σ : ℝ)
    (p : Columns (n+2) × ℝ × ℝ × ℝ) :=
  (lossFactor n hα ψ i p : ℂ) * (p.2.1:ℂ)^(s z) *
    Ji s w ν D z i (lossPhase n α i σ p) p.2.1

/-- A single summand before the lag integral. -/
def lossAtom (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν : ℝ) (z : ℂ) (i : ℕ) (σ : ℝ)
    (p : (Columns (n+2) × ℝ × ℝ × ℝ) × ℝ) :=
  (lossFactor n hα ψ i p.1 : ℂ) * (p.1.2.1:ℂ)^(s z) *
    ((p.2:ℂ)^(exponent ν z-1) * A s w z p.2 p.1.2.1 * (z-p.2)^i *
      Complex.exp ((z-p.2) * lossPhase n α i σ p.1))

end CLRT.ABC
