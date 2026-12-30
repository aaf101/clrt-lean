module

public import CLRT.FavorField
public import CLRT.RateClasses

/-! Power requirements on the directional part of the mixture in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real FirstOrder Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b B d r t ε α z C c γ L : ℝ}

structure Directional (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) (K : ℝ) : Prop where
  positive : 0 < K
  similar : CondSimilar α ψ
  evenS : ∀ S T, ψ.reject (-S,T) = ψ.reject (S,T)
  evenT : ∀ S T, ψ.reject (S,-T) = ψ.reject (S,T)
  lower : ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
    let gainAt := Rates.gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1;
      -(K*a^2*exp (-(a^2)/2+K*a)) ≤ gainAt ∧ (a ≤ 3*b →
          -(K*a^2*exp (-(a^2)/2)*cosh (a*zStar hα)/(1+b)^4) ≤ gainAt)
  preferred : ∀ a : ℝ, 0 < a → ∃ k : ℝ, 0 < k ∧ ∀ᶠ b : ℝ in atTop,
    k*axisRate n b/b^2 ≤ Rates.gain (columnsLaw (a • axis n) (b • axis n)) ψ (clrtLevel n hα).1

end CLRT.Favor
