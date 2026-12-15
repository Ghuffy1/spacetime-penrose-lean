import JSPPenrose.PhysicalJetRate
import JSPPenrose.ExteriorMetricEntry

/-! Identification of the intrinsic height and the entries of the deformed metric with functions of the coordinate state. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem dual_coordinates (f : SpatialPoint → ℝ) (y : SpatialPoint) :
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ f y)).ofLp =
      Exterior.grad f y := by
  funext i
  let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ f y)
  change v i = fderiv ℝ f y (spatialDirection i)
  rw [← EuclideanSpace.inner_basisFun_real SpatialIndex v i,EuclideanSpace.basisFun_apply]
  exact InnerProductSpace.toDual_symm_apply (x:=spatialDirection i) (y:=fderiv ℝ f y)

omit [T2Space M] in
theorem square_identification (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f z : SpatialPoint → ℝ) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    let s := mkState (c.metricInCoordinates data) f z y
    stateSquare c data (fieldFluxState f z y) = FixedProfileJet.slopeNormSq s.1⁻¹ (reduced s) := by
  intro s
  have h := (c.metricInCoordinates_posDef data hy).inv.posSemidef.dotProduct_mulVec_nonneg
    (Exterior.grad f y)
  simp only [star_trivial] at h
  unfold stateSquare fieldFluxState Elliptic.matrixCLM
  rw [Matrix.inner_toEuclideanCLM,dual_coordinates]
  exact (max_eq_right h).symm

omit [T2Space M] in
theorem height_identification (P : ExhaustionData data) (c : SmoothCoordinateChart M)
    (F Z : M → ℝ) {y : SpatialPoint} (hy : y ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c.chart.symm y)) :
    P.hChart c F Z y = ht P.n P.positive ((P.endFields c F Z).state y) := by
  rw [P.height_eq_state c F Z hy hf,stateHeight,square_identification _ _ _ _ hy]
  rfl

theorem LocalLimit.physical_entry (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) (i j : SpatialIndex) :
    P.physical c G.F G.Z y i j =
      physicalEntry P.n P.positive i j ((P.endFields c G.F G.Z).state y) := by
  have h := P.height_identification c G.F G.Z hy
    ((G.regular.1 _).mdifferentiableAt one_ne_zero)
  simp only [physical,graph,WarpedGraph.metric,lapse,Function.comp_apply,h]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
