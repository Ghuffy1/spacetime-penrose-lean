import JSPPenrose.DriftStateIdentification

/-! Positive definiteness holds throughout the finite-dimensional flux state space over a valid chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance PrincipalStatePositiveMeas : MeasurableSpace M := borel M
local instance PrincipalStatePositiveBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CoupledWarp
open scoped Matrix.Norms.Elementwise

omit [T2Space M] in
theorem principal_state_pos (e : SmoothCoordinateChart M) (d : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (u : SecondFluxState) (hu : u.1 ∈ e.chart.target) :
    ((secondFluxStateMaps e d scale hs u).1).PosDef := by
  have hq : 0 ≤ stateSquare e d u := by
    unfold stateSquare Elliptic.matrixCLM
    rw [Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using
      (e.metricInCoordinates_posDef d hu).inv.posSemidef.dotProduct_mulVec_nonneg
        ((InnerProductSpace.toDual ℝ SpatialPoint).symm u.2.2).ofLp
  let f := (u.2.2 : SpatialPoint → ℝ)
  let z : SpatialPoint → ℝ := fun _ => u.2.1
  have he : fieldFluxState f z u.1 = u := by
    simp only [fieldFluxState,f,z,u.2.2.fderiv]
  have PD : Matrix.PosDef (fun i k => chartHeightAxial e d scale hs z f u.1 i k) := by
    rw [chart_axial_eq_trace_principal e d scale hs f z u.1 hu]
    exact tracePrincipal_posDef _ (e.metricInCoordinates_posDef d hu).inv scale hs _
  let t := stateHeight e d scale hs u
  have hρ := e.volumeDensity_pos d hu
  have hl := profileLapse_pos scale t
  have hw : 0 < 4 * chartFluxWeight e d scale hs z f u.1 := by
    change 0 < 4 * (e.volumeDensity d u.1 * (Real.exp (2*stateHeight e d scale hs (fieldFluxState f z u.1)) *
      profileLapse scale (stateHeight e d scale hs (fieldFluxState f z u.1)) *
      Real.sqrt (1 + profileLapse scale (stateHeight e d scale hs (fieldFluxState f z u.1)) ^ 2 *
        stateSquare e d (fieldFluxState f z u.1))))
    rw [he]
    dsimp only [t] at hl
    positivity
  have eq : (secondFluxStateMaps e d scale hs u).1 =
      (4 * chartFluxWeight e d scale hs z f u.1) •
        (fun i k => chartHeightAxial e d scale hs z f u.1 i k : CovariantTensor) := by
    ext i k
    have h := (second_flux_state_matches e d scale 1 hs f z u.1 k).1 i
    rw [he] at h
    exact h
  rw [eq]
  exact PD.smul hw

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
