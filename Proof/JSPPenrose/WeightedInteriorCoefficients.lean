module

public import JSPPenrose.ConormalCoordinatePrincipal
public import JSPPenrose.FiniteGradientRepresentation
public import JSPPenrose.ScalarCoefficientExtension

/-!
An arbitrary smooth positive intrinsic weighted tensor has its actual
positive divergence-form matrix in every interior chart. The ordinary
metric remains the coordinate volume density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Matrix Metric Set EllipticPdes.Sobolev
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def weightedPrincipal (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ) : TensorField :=
  fun point row column => chart.volumeDensity data point * (4 * weight (chart.chart.symm point)) *
    tensor (chart.chart.symm point) (chart.coordinateCovectorGradient data row (chart.chart.symm point))
      (chart.coordinateCovectorGradient data column (chart.chart.symm point))

def weightedSource (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (source : M → ℝ) : SpatialPoint → ℝ :=
  fun point => chart.volumeDensity data point * source (chart.chart.symm point)

theorem coordinateCovectorGradient_smoothAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (index : SpatialIndex) {point : M} (hpoint : point ∈ chart.chart.source) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (chart.coordinateCovectorGradient data index other)) point := by
  apply data.gradient_smooth
  exact (EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.comp_contMDiffAt
    (chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hpoint))

theorem coordinateCovectorGradient_independent (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    LinearIndependent ℝ (fun index => chart.coordinateCovectorGradient data index (chart.chart.symm point)) := by
  classical
  let base := chart.chart.symm point
  let derivative := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart base
  have hinvertible : derivative.IsInvertible := ⟨chart.chart_differentiable.mfderiv (chart.chart.map_target hpoint), rfl⟩
  have hcoordinate (index : SpatialIndex) (vector : SpatialTangent base) :
      mvfderiv (I := 𝓡∂ 3) (fun other => chart.chart other index) base vector =
        (show SpatialPoint from derivative vector) index := by
    let projection := EuclideanSpace.proj (𝕜 := ℝ) index
    have h := mvfderiv_comp_apply base projection.differentiableAt.mdifferentiableAt
      ((chart.chart_smooth.contMDiffAt
        (chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint))).mdifferentiableAt
          (by simp)) vector
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact h
  apply Fintype.linearIndependent_iff.mpr
  intro coefficients hzero index
  let vector := derivative.inverse (spatialDirection index)
  have hvector : derivative vector = spatialDirection index := hinvertible.self_apply_inverse _
  have hpairing := congrArg (fun tangent => data.metric.inner base tangent vector) hzero
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    map_zero, _root_.zero_apply, coordinateCovectorGradient] at hpairing
  change (∑ i, coefficients i * data.metric.inner base
    (data.gradient (fun q => chart.chart q i) base) vector) = 0 at hpairing
  simp only [data.gradient_pairing, hcoordinate] at hpairing
  change (∑ other, coefficients other * (show SpatialPoint from derivative vector) other) = 0 at hpairing
  rw [hvector] at hpairing
  simpa only [spatialDirection, EuclideanSpace.single, PiLp.single, PiLp.toLp_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hpairing

theorem weightedPrincipal_contDiffAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    (htensor : ContMDiff (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point (tensor point)))
    (hweight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (chart.weightedPrincipal data tensor weight) point := by
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  have hsource := chart.chart.map_target hpoint
  have htensorAt := SmoothInitialData.tensorEvaluation_smoothAt (htensor (chart.chart.symm point))
    (chart.coordinateCovectorGradient_smoothAt data row hsource)
    (chart.coordinateCovectorGradient_smoothAt data column hsource)
  have hentry := htensorAt.comp point (chart.inverse_smooth.contMDiffAt
    (chart.chart.open_target.mem_nhds hpoint))
  exact ((chart.volumeDensity_contDiffAt data hpoint).mul
    (contDiffAt_const.mul (chart.scalar_contDiffAt weight hweight hpoint))).mul hentry.contDiffAt

theorem weightedSource_contDiffAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (source : M → ℝ) (hsource : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ source)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (chart.weightedSource data source) point :=
  (chart.volumeDensity_contDiffAt data hpoint).mul (chart.scalar_contDiffAt source hsource hpoint)

theorem weightedPrincipal_posDef (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    (hsymmetric : ∀ point first second, tensor point first second = tensor point second first)
    (hpositive : ∀ point (vector : SpatialTangent point), vector ≠ 0 → 0 < tensor point vector vector)
    (hweight : ∀ point, 0 < weight point)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    (chart.weightedPrincipal data tensor weight point).PosDef := by
  classical
  let base := chart.chart.symm point
  let vectors := fun index => chart.coordinateCovectorGradient data index base
  have hindependent : LinearIndependent ℝ vectors := chart.coordinateCovectorGradient_independent data hpoint
  let basis : Module.Basis SpatialIndex ℝ (SpatialTangent base) :=
    basisOfLinearIndependentOfCardEqFinrank hindependent (by
      change Fintype.card SpatialIndex = Module.finrank ℝ SpatialPoint
      simp only [finrank_euclideanSpace])
  have hbasis : (basis : SpatialIndex → SpatialTangent base) = vectors :=
    coe_basisOfLinearIndependentOfCardEqFinrank hindependent _
  let factor := chart.volumeDensity data point * (4 * weight base)
  have hfactor : 0 < factor := mul_pos (chart.volumeDensity_pos data hpoint) (mul_pos (by norm_num) (hweight base))
  let form := factor • (tensor base).toBilinForm
  have hsymm : form.IsSymm := ⟨fun first second => by
    change factor * tensor base first second = factor * tensor base second first
    rw [hsymmetric base first second]⟩
  have hpos : form.toQuadraticMap.PosDef := by
    intro vector hvector
    change 0 < factor * tensor base vector vector
    exact mul_pos hfactor (hpositive base vector hvector)
  have hmatrix := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix basis form hsymm).mp hpos
  have hequal : form.toMatrix basis = chart.weightedPrincipal data tensor weight point := by
    ext row column
    rw [LinearMap.BilinForm.toMatrix_apply, congrFun hbasis row, congrFun hbasis column]
    rfl
  rwa [hequal] at hmatrix

theorem weightedPrincipal_pairing (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.volumeDensity data point * (4 * weight (chart.chart.symm point) *
      tensor (chart.chart.symm point) (data.gradient first (chart.chart.symm point))
        (data.gradient second (chart.chart.symm point))) =
      ∑ row, ∑ column, chart.weightedPrincipal data tensor weight point row column *
        partialD row (first ∘ chart.chart.symm) point * partialD column (second ∘ chart.chart.symm) point := by
  rw [chart.gradient_eq_coordinateCovector_sum data first hfirst hpoint,
    chart.gradient_eq_coordinateCovector_sum data second hsecond hpoint]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  dsimp only [weightedPrincipal]
  ring

end

end JSPPenrose.SmoothCoordinateChart
