import JSPPenrose.ExhaustionCurvatureEquation

/-! Nonnegativity of the quadratic term follows by using a normal chart adapted to the first gradient at each point. -/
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

open Deformation
variable {P}

theorem LocalLimit.system_Q (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    (G.system c).Q x =
      IntrinsicFixedProfileSecondMap.quadratic data G.Z G.F P.n P.positive (c.chart.symm x) :=
  original_chart_quadratic c data G.F G.Z P.n P.positive x hx (G.first_equation.1 _) (G.regular.2 _)

theorem LocalLimit.quadratic_nonneg (G : P.LocalLimit) (p : M) :
    0 ≤ IntrinsicFixedProfileSecondMap.quadratic data G.Z G.F P.n P.positive p := by
  obtain ⟨c,_,h0,idp,_,_,hg,_,haxis⟩ := exists_slope_aligned_normal_chart data
    G.F p (P.geom.interior p) ((G.regular.1 p).mdifferentiableAt one_ne_zero)
  have eq := G.system_Q c h0
  rw [idp] at eq
  let S := G.system c
  have inv : S.inv 0 = 1 := by
    change (c.metricInCoordinates data 0)⁻¹ = 1
    rw [hg,inv_one]
  have sym : ∀ i j, (S.jet 0).2.2.2 i j = (S.jet 0).2.2.2 j i :=
    CoordinateConformal.hessian_symmetric S.g S.f
      (fun i j => funext fun y => c.metricInCoordinates_symmetric data y i j)
      (c.scalar_contDiffAt_of_contMDiffAt_two G.F h0 (G.first_equation.1 _))
  rw [← eq]
  change 0 ≤ FixedProfileJet.quadratic (S.inv 0) (S.K 0) P.n P.positive (S.jet 0)
  rw [inv]
  apply le_trans _ (orthonormal_axial_quadratic_controls_height (S.K 0) P.n P.positive (S.jet 0)
    haxis (c.tensorInCoordinates_symmetric data 0) sym)
  have hd := FixedProfileJet.denominator_pos 1 P.n P.positive (S.jet 0)
  positivity

theorem LocalLimit.system_Q_nonneg (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) : 0 ≤ (G.system c).Q x := by
  rw [G.system_Q c hx]
  exact G.quadratic_nonneg _

end JSPPenrose.FixedProfileJet.ExhaustionData
