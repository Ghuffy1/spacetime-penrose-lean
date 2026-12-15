import JSPPenrose.ClassicalFluxTest

/-! The scalar flux and the capillary source have opposite divergence on every interior chart of the exhaustion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)


def frame (d : SmoothInitialData M) (c : SmoothCoordinateChart M) (y : SpatialPoint) :=
  CoupledWarp.positiveMatrixFrame ((c.metricInCoordinates d y)⁻¹)

def density (d : SmoothInitialData M) (c : SmoothCoordinateChart M) (y : SpatialPoint) :=
  Real.sqrt (c.metricInCoordinates d y).det

def forceTensor (d : SmoothInitialData M) (c : SmoothCoordinateChart M) (y : SpatialPoint) :=
  CoordinateInitialData.matrixForm (c.tensorInCoordinates d y)

def flux (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ) (y : SpatialPoint) : SpatialPoint :=
  metricViscousProfileFlux P.n P.positive (frame data c) (density data c) z 0 y (_root_.gradient f y)

def load (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  metricProfileSource P.n P.positive (frame data c) (density data c) z
    (forceTensor data c) (_root_.gradient z) y (_root_.gradient f y)

def force (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  P.load c f z y - P.τ * density data c y * f y

theorem flux_balance (u : P.Solution) (c : SmoothCoordinateChart M) {U : Set SpatialPoint}
    (ho : IsOpen U) (ht : U ⊆ c.chart.target)
    (hi : ∀ y ∈ U, c.chart.symm y ∈ interior (P.cut u.r)) :
    let f := u.F ∘ c.chart.symm
    let z := u.Z ∘ c.chart.symm
    ContDiffOn ℝ 1 (P.flux c f z) U ∧ ContinuousOn (P.force c f z) U ∧
      ∀ φ : SpatialPoint → ℝ, IsTestFn U φ →
        (∫ y in U, inner ℝ (P.flux c f z y) (_root_.gradient φ y)) =
          ∫ y in U, P.force c f z y * φ y := by
  intro f z
  obtain ⟨h,eq⟩ := P.classical_first u c
  have b := divergence_of_classical_coupled_trace ⟨U,ho⟩ (c.metricInCoordinates data)
    (c.tensorInCoordinates data) h z f
    (fun y hy => (c.metricInCoordinates_contDiffAt data (ht hy)).contDiffWithinAt)
    (fun y hy => (c.tensorInCoordinates_contDiffAt data (ht hy)).contDiffWithinAt)
    (fun y hy => (c.scalar_contDiffAt_of_contMDiffAt_one u.Z (ht hy)
      (u.equations.second_regular.contMDiffAt
        (mem_interior_iff_mem_nhds.mp (hi y hy)))).contDiffWithinAt)
    (fun y hy => c.metricInCoordinates_posDef data (ht hy))
    (fun i j => funext fun y => c.metricInCoordinates_symmetric data y i j)
    (fun y hy => (eq y (ht hy) (hi y hy)).1.contDiffWithinAt)
    P.n P.positive 0 P.τ (fun y hy => (eq y (ht hy) (hi y hy)).2.1)
    (fun y hy => (eq y (ht hy) (hi y hy)).2.2)
  exact ⟨b.1,b.2.1,test_of_divergence ho _ _ b.1 b.2.2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
