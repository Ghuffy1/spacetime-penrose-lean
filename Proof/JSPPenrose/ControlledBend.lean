import JSPPenrose.TimelikeBend
import JSPPenrose.BentComparison
import JSPPenrose.PositiveFamily

/-! The splice can be made with a fixed positive comparison constant, independent of deficit tolerance and radius. -/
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

structure ControlledSplice (g k : TensorField) (m B R η c : ℝ) (S : Set FirstData)
    (G K : Field) : Prop extends BentSplice g k m B R η S G K where
  positive : ∀ z : E, R/2 < ‖z‖ → (toTensor G z).PosDef
  comparison : ∀ z : E, R/2 < ‖z‖ → ∀ v, c * normForm (g z) v ≤ normForm (toTensor G z) v

theorem controlled_bend (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hd : e.HasRequiredDecay data) (hi : data.HasIntegrableConstraints)
    (he : data.SatisfiesDominantEnergyCondition) (h : ‖q.momentum‖ < q.energy) :
    ∃ B : ℝ, 6 < B ∧ ∃ S : Set FirstData, PositiveFamily S ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ R : ℝ in atTop, ∃ G K : Field,
        ControlledSplice (e.metricInCoordinates data) (e.tensorInCoordinates data)
          q.mass B R η c S G K := by
  obtain ⟨B,hB,S,hS,hs⟩ := timelike_bend q hd hi he h
  obtain ⟨b,_,_,hm⟩ := plane_realizes q h
  have hp : 0 < q.mass := hm ▸ b.positive
  obtain ⟨a,ha,hu⟩ := hS.lower
  refine ⟨B,hB,S,hS,min a 1/2,by positivity,by linarith [min_le_right a 1],fun η hη => ?_⟩
  filter_upwards [hs η hη,(original_constraints hd hi).flat,eventually_gt_atTop 0]
    with R hR hf hr
  obtain ⟨G,K,hg⟩ := hR
  have hv (z : E) (hz : R/2 < ‖z‖) := hg.comparison hr hp hS ha hu (hf z hz.le) hz
  exact ⟨G,K,hg,fun z hz => (hv z hz).1,fun z hz => (hv z hz).2⟩

end JSPPenrose.RestCorrection
