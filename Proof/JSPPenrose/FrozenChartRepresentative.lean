import JSPPenrose.FrozenInteriorHolder
import JSPPenrose.ArtificialSphereNeighborhood
import JSPPenrose.RelativeRepresentativeGluing
import JSPPenrose.PreparedTwoEndBoundaryGraph

/-! A local C¹ representative including the zero Dirichlet trace and a
positive Hölder exponent for each coordinate derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph
open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology
open EllipticPdes.Sobolev
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance frozenChartMeasurableSpace : MeasurableSpace M := borel M
local instance frozenChartBorelSpace : BorelSpace M := ⟨rfl⟩

def FrozenChartRepresentative (data : SmoothInitialData M) (D : Set M) (f : M → ℝ)
    (p : M) : Prop :=
  ∃ e : SmoothCoordinateChart M, ∃ z : SpatialPoint, ∃ r > (0 : ℝ),
    let U := e.representativeNeighborhood (ball z r)
    p ∈ U ∧ ∃ w : SpatialPoint → ℝ, ContDiffOn ℝ 1 w (ball z r) ∧
      (w ∘ e.chart =ᵐ[data.volume.restrict (U ∩ interior D)] f) ∧
      (∀ q ∈ U ∩ frontier (interior D), w (e.chart q) = 0) ∧
      ∀ i : SpatialIndex, ∃ α > (0 : ℝ), ∃ L ≥ (0 : ℝ),
        ∀ x ∈ ball z r, ∀ y ∈ ball z r,
          |partialD i w y - partialD i w x| ≤ L * dist y x ^ α

end JSPPenrose.ManifoldMixedGraph
