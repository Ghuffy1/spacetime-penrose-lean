module

public import JSPPenrose.EndEscape
public import JSPPenrose.CompactModificationCharges
public import JSPPenrose.SupportedTransplantCompleteness

/-!
Compactly supported changes of the actual metric and tensor preserve
the original asymptotic end, its differentiated decay and ADM charges.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_coordinate_tail_eq_of_eq_off_compact
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay original)
    {compactSet : Set M} (hcompact : IsCompact compactSet)
    (hmetric : ∀ point ∉ compactSet, modified.metric.inner point = original.metric.inner point)
    (htensor : ∀ point ∉ compactSet,
      modified.secondFundamentalForm point = original.secondFundamentalForm point) :
    ∃ radius > (0 : ℝ), ∀ coordinate : SpatialPoint, radius < ‖coordinate‖ →
      endChart.metricInCoordinates modified coordinate = endChart.metricInCoordinates original coordinate ∧
        endChart.tensorInCoordinates modified coordinate = endChart.tensorInCoordinates original coordinate := by
  obtain ⟨radius, hradius, havoids⟩ :=
    endChart.exists_radius_avoiding_compact original hdecay hcompact
  refine ⟨radius, hradius, ?_⟩
  intro coordinate hcoordinate
  have hpoint := havoids coordinate hcoordinate
  constructor
  · ext first second
    change modified.metric.inner (endChart.chart.symm coordinate)
        (endChart.inverseDifferential coordinate (spatialDirection first))
        (endChart.inverseDifferential coordinate (spatialDirection second)) =
      original.metric.inner (endChart.chart.symm coordinate)
        (endChart.inverseDifferential coordinate (spatialDirection first))
        (endChart.inverseDifferential coordinate (spatialDirection second))
    rw [hmetric _ hpoint]
  · ext first second
    change modified.secondFundamentalForm (endChart.chart.symm coordinate)
        (endChart.inverseDifferential coordinate (spatialDirection first))
        (endChart.inverseDifferential coordinate (spatialDirection second)) =
      original.secondFundamentalForm (endChart.chart.symm coordinate)
        (endChart.inverseDifferential coordinate (spatialDirection first))
        (endChart.inverseDifferential coordinate (spatialDirection second))
    rw [htensor _ hpoint]

theorem hasRequiredDecay_of_eq_off_compact
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay original)
    {compactSet : Set M} (hcompact : IsCompact compactSet)
    (hmetric : ∀ point ∉ compactSet, modified.metric.inner point = original.metric.inner point)
    (htensor : ∀ point ∉ compactSet,
      modified.secondFundamentalForm point = original.secondFundamentalForm point) :
    endChart.HasRequiredDecay modified := by
  obtain ⟨radius, _hradius, hfields⟩ :=
    endChart.exists_coordinate_tail_eq_of_eq_off_compact original modified hdecay hcompact hmetric htensor
  obtain ⟨rate, hrate, hmetricDecay, htensorDecay⟩ := hdecay
  refine ⟨rate, hrate, ?_, ?_⟩
  · apply tensorDecay_of_coordinate_tail_eq (radius := radius) _ hmetricDecay
    intro coordinate hcoordinate
    rw [(hfields coordinate hcoordinate).1]
  · apply tensorDecay_of_coordinate_tail_eq (radius := radius) _ htensorDecay
    intro coordinate hcoordinate
    exact (hfields coordinate hcoordinate).2

def chargesOfEqOffCompact
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay original)
    {compactSet : Set M} (hcompact : IsCompact compactSet)
    (hmetric : ∀ point ∉ compactSet, modified.metric.inner point = original.metric.inner point)
    (htensor : ∀ point ∉ compactSet,
      modified.secondFundamentalForm point = original.secondFundamentalForm point)
    (charges : ADMCharges (endChart.metricInCoordinates original) (endChart.tensorInCoordinates original)) :
    ADMCharges (endChart.metricInCoordinates modified) (endChart.tensorInCoordinates modified) := by
  let witness :=
    endChart.exists_coordinate_tail_eq_of_eq_off_compact original modified hdecay hcompact hmetric htensor
  let radius := Classical.choose witness
  have hfields := (Classical.choose_spec witness).2
  exact charges.ofCoordinateTailEq radius
    (fun coordinate hcoordinate => (hfields coordinate hcoordinate).1)
    (fun coordinate hcoordinate => (hfields coordinate hcoordinate).2)

theorem chargesOfEqOffCompact_values
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay original)
    {compactSet : Set M} (hcompact : IsCompact compactSet)
    (hmetric : ∀ point ∉ compactSet, modified.metric.inner point = original.metric.inner point)
    (htensor : ∀ point ∉ compactSet,
      modified.secondFundamentalForm point = original.secondFundamentalForm point)
    (charges : ADMCharges (endChart.metricInCoordinates original) (endChart.tensorInCoordinates original)) :
    let modifiedCharges := endChart.chargesOfEqOffCompact original modified hdecay hcompact hmetric htensor charges
    modifiedCharges.energy = charges.energy ∧ modifiedCharges.momentum = charges.momentum ∧
      modifiedCharges.mass = charges.mass := ⟨rfl, rfl, rfl⟩

end

end JSPPenrose.AsymptoticEnd
