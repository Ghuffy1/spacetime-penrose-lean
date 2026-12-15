import JSPPenrose.PlaneVacuum

/-! The timelike end admits corrected replacement by an exact vacuum reference with the prescribed rest mass. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

theorem timelike_splice (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hd : e.HasRequiredDecay data) (hi : data.HasIntegrableConstraints)
    (he : data.SatisfiesDominantEnergyCondition) (h : ‖q.momentum‖ < q.energy) :
    ∃ b : Boost, b.m = q.mass ∧ b.adm.energy = q.energy ∧ b.adm.momentum = q.momentum ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η →
        ∀ᶠ R : ℝ in atTop, ∃ G K : Field, ChartSplice (e.metricInCoordinates data)
          (e.tensorInCoordinates data) b.planeMetric b.planeK R ε η G K := by
  obtain ⟨b,h₁,h₂,h₃⟩ := plane_realizes q h
  exact ⟨b,h₃,h₁,h₂,fun _ _ hε hη => original_splice q hd hi he b.plane_constraints
    (fun _ hx => b.plane_dec hx) b.adm h₁ h₂ hε hη⟩

end JSPPenrose.RestCorrection
