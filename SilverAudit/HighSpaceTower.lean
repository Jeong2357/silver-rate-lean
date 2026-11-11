-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighSourceData

namespace SilverAudit.HighInterpolation
noncomputable section

/-- Eight fresh orthogonal coordinates for each successive high tile. -/
def SpaceTower (E : Type*) : ℕ → Type _
  | 0 => E
  | n+1 => WithLp 2 (SpaceTower E n × EuclideanSpace ℝ (Fin 8))

instance spaceTowerNormed (E : Type*) [NormedAddCommGroup E] (n : ℕ) : NormedAddCommGroup (SpaceTower E n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedAddCommGroup E)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedAddCommGroup (WithLp 2 (SpaceTower E n × EuclideanSpace ℝ (Fin 8))))

instance spaceTowerInner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    InnerProductSpace ℝ (SpaceTower E n) := by
  induction n with
  | zero => exact inferInstanceAs (InnerProductSpace ℝ E)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (SpaceTower E n × EuclideanSpace ℝ (Fin 8))))

instance spaceTowerFinite (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) :
    FiniteDimensional ℝ (SpaceTower E n) := by
  induction n with
  | zero => exact inferInstanceAs (FiniteDimensional ℝ E)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (FiniteDimensional ℝ (WithLp 2 (SpaceTower E n × EuclideanSpace ℝ (Fin 8))))

end
end SilverAudit.HighInterpolation
