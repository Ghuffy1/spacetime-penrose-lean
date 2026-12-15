import JSPPenrose.HorizonFaceDomain
import JSPPenrose.EndStationaryBoost

/-! Transport a smooth end chart to a restricted manifold with adapted axes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Restriction

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}

open Patch.Chart Twist


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 155000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Static M} {S : Slice P} {i : M → X}
  (O : Restriction S R i)



variable (c : SmoothCoordinateChart X) (J : E ≃L[ℝ] E)

def localMap : OpenPartialHomeomorph M X where
  source := univ
  target := Set.range i
  toFun := i
  invFun := O.r
  map_source' y _ := ⟨y,rfl⟩
  map_target' _ _ := mem_univ _
  left_inv' y _ := O.inverse y
  right_inv' _ h := inv_eq O h
  open_source := isOpen_univ
  open_target := O.openMap.isOpen_range
  continuousOn_toFun := O.smooth.continuous.continuousOn
  continuousOn_invFun _ h := (reg_at O h).continuousAt.continuousWithinAt

def adapted : SmoothCoordinateChart M where
  chart := ((O.localMap).trans c.chart).trans J.toHomeomorph.toOpenPartialHomeomorph
  chart_smooth := by
    intro y hy
    have hc : i y ∈ c.chart.source := hy.1.2
    have hh := (c.chart_smooth _ hc).contMDiffAt (c.chart.open_source.mem_nhds hc)
    exact ((J.contDiff.contMDiff.contMDiffAt).comp y
      (hh.comp y (O.smooth y))).contMDiffWithinAt
  inverse_smooth := by
    intro z hz
    have hc : J.symm z ∈ c.chart.target := hz.2.1
    have hi : c.chart.symm (J.symm z) ∈ Set.range i := hz.2.2
    have hh := (c.inverse_smooth _ hc).contMDiffAt (c.chart.open_target.mem_nhds hc)
    exact ((reg_at O hi).comp z
      (hh.comp z J.symm.contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt

lemma adapted_apply (y : M) : (O.adapted c J).chart y = J (c.chart (i y)) := rfl

lemma adapted_source (y : M) : y ∈ (O.adapted c J).chart.source ↔ i y ∈ c.chart.source :=
  ⟨fun hy => hy.1.2,fun h => ⟨⟨mem_univ _,h⟩,mem_univ _⟩⟩

lemma adapted_target (z : E) : z ∈ (O.adapted c J).chart.target ↔
    J.symm z ∈ c.chart.target ∧ c.chart.symm (J.symm z) ∈ Set.range i :=
  ⟨fun hz => hz.2,fun h => ⟨mem_univ _,h⟩⟩

lemma adapted_inverse (hz : z ∈ (O.adapted c J).chart.target) :
    i ((O.adapted c J).chart.symm z) = c.chart.symm (J.symm z) := inv_eq O hz.2.2

end Robinson.Restriction

end JSPPenrose.FixedProfileJet.ExhaustionData
