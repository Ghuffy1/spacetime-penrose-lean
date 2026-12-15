import JSPPenrose.ChartRepair

/-! A uniform chart construction for every timelike input with the required decay, dominant energy condition and constraint integrability. -/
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

theorem chart_repair (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hd : e.HasRequiredDecay data) (hi : data.HasIntegrableConstraints)
    (he : data.SatisfiesDominantEnergyCondition) (h : ‖q.momentum‖ < q.energy) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ c ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ R : ℝ in atTop, ∃ G K : Field, ∃ u : E → ℝ,
        ChartRepair (e.metricInCoordinates data) (e.tensorInCoordinates data)
          q.mass A R ε c G K u := by
  obtain ⟨B,hB,S,hS,c,hc,hc',hb⟩ := controlled_bend q hd hi he h
  obtain ⟨b,_,_,hm⟩ := plane_realizes q h
  have hp : 0 < q.mass := hm ▸ b.positive
  obtain ⟨C,δ,hp'⟩ := hS.parameters hB
  refine ⟨B+2,c,by linarith only [hB],hc,hc',fun ε hε => ?_⟩
  filter_upwards [hb (ε*δ) (mul_pos hε hp'.speed),eventually_ge_atTop q.mass,
    (repairValue_limit (B+1) C ε).eventually_lt_const (by norm_num : (1:ℝ)<2)]
    with R hR hr hu
  obtain ⟨G,K,hs⟩ := hR
  exact ⟨G,K,_,hp'.finish hs hp hr hε hu.le⟩

end JSPPenrose.RestCorrection
