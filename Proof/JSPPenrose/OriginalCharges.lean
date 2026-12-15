import JSPPenrose.ExteriorConstraints
import JSPPenrose.CoordinateScalarCurvature
import JSPPenrose.DecayContractions
import JSPPenrose.MomentumIntegrability

/-! The constraint hypotheses and ADM charges on the original asymptotic chart. -/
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

theorem original_constraints (hd : e.HasRequiredDecay data)
    (hi : data.HasIntegrableConstraints) :
    ExteriorConstraints (e.metricInCoordinates data) (e.tensorInCoordinates data) e.radius := by
  obtain ⟨r,_,_,hu,_⟩ := e.exists_radius_energy_and_scalarCurvature_integrable data hd hi
  obtain ⟨s,_,_,hv⟩ := e.exists_radius_momentumDensity_integrable data hd hi
  have he (x : E) (hx : e.radius < ‖x‖) : x ∈ e.chart.target := by
    simpa [e.chart_target] using hx
  exact ⟨e.radius_pos,fun x hx => e.metricInCoordinates_contDiffAt data (he x hx),
    fun x hx => e.tensorInCoordinates_contDiffAt data (he x hx),
    fun x _ => e.metricInCoordinates_symmetric data x,
    fun x _ => e.tensorInCoordinates_symmetric data x,hd,⟨r,hu⟩,fun i => ⟨s,hv i⟩⟩

theorem original_charges (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hd : e.HasRequiredDecay data) (hi : data.HasIntegrableConstraints) :
    Charged (offset e.radius (e.metricInCoordinates data))
      (extend e.radius (e.tensorInCoordinates data)) q.energy q.momentum :=
  (original_constraints hd hi).charged q

omit [T2Space M] in
theorem original_margin (hd : data.SatisfiesDominantEnergyCondition)
    {x : E} (hx : 3 * e.radius < ‖x‖) :
    0 ≤ margin (restore (offset e.radius (e.metricInCoordinates data)))
      (extend e.radius (e.tensorInCoordinates data)) x := by
  rw [← dec_iff_margin]
  have he : x ∈ e.chart.target := by
    rw [e.chart_target]
    exact show e.radius < ‖x‖ from by linarith [e.radius_pos]
  apply (dominantEnergyAt_congr (coordinate_tail_germ _ (extend_metric e.radius_pos _) hx)
    (coordinate_tail_germ _ (extend_equal e.radius_pos _) hx)).mpr
  exact (e.intrinsicDominantEnergyAt_iff_coordinates data he).mp (hd _)

end JSPPenrose.RestCorrection
