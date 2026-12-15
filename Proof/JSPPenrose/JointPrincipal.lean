import JSPPenrose.ProfileMetricAxialPrincipal
import JSPPenrose.JointCordesEnergy

/-! Continuity of the coordinate principal matrix and positivity of the flux weight at every slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CoupledWarp
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Matrix

theorem rawCoordinate_fields_continuousOn
    {X : Type*} [TopologicalSpace X]
    (scale : ℝ) (hscale : 0 < scale) (region : Set X)
    (matrix : X → CovariantTensor) (prescribed : X → ℝ) (covector : X → SpatialPoint)
    (hmatrix : ContinuousOn matrix region) (hprescribed : ContinuousOn prescribed region)
    (hcovector : ContinuousOn covector region)
    (hnonnegative : ∀ point ∈ region,
      0 ≤ inner ℝ (covector point) (Elliptic.matrixCLM (matrix point) (covector point))) :
    ContinuousOn (fun point => rawCoordinateHeight scale hscale
      (matrix point) (prescribed point) (covector point)) region ∧
    ContinuousOn (fun point => rawCoordinateFluxWeight scale hscale
      (matrix point) (prescribed point) (covector point)) region ∧
    ContinuousOn (fun point => rawCoordinatePrincipal scale hscale
      (matrix point) (prescribed point) (covector point)) region := by
  let raised := fun point => Elliptic.matrixCLM (matrix point) (covector point)
  let normSq := fun point => inner ℝ (covector point) (raised point)
  let height := fun point => rawCoordinateHeight scale hscale
    (matrix point) (prescribed point) (covector point)
  have hmatrixMap : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hraised : ContinuousOn raised region :=
    (hmatrixMap.comp_continuousOn hmatrix).clm_apply hcovector
  have hnorm : ContinuousOn normSq region := hcovector.inner hraised
  have hheight : ContinuousOn height region :=
    (profileHeight_contDiff (V := ℝ) scale hscale).continuous.comp_continuousOn
      (hprescribed.prodMk hnorm.sqrt)
  have hlapse : ContinuousOn (fun point => profileLapse scale (height point)) region :=
    (profileLapse_contDiff scale).continuous.comp_continuousOn hheight
  have hslope : ContinuousOn (fun point => logarithmicSlope (profileLapse scale) (height point)) region := by
    simpa only [logarithmicSlope_profileLapse] using!
      (profileSlope_contDiff scale).continuous.comp_continuousOn hheight
  let denominator := fun point => 1 + profileLapse scale (height point) ^ 2 * normSq point
  have hdenominator : ContinuousOn denominator region :=
    continuousOn_const.add ((hlapse.pow 2).mul hnorm)
  have hdenominatorPositive (point : X) (hp : point ∈ region) : 0 < denominator point := by
    have hnormPoint := hnonnegative point hp
    change 0 ≤ normSq point at hnormPoint
    dsimp only [denominator]
    positivity
  have hweight : ContinuousOn (fun point => rawCoordinateFluxWeight scale hscale
      (matrix point) (prescribed point) (covector point)) region :=
    hlapse.div hdenominator.sqrt
      (fun point hp => (Real.sqrt_pos.mpr (hdenominatorPositive point hp)).ne')
  have hresponse : ContinuousOn (fun point =>
      normSquareResponse (profileLapse scale) (height point) (normSq point)) region :=
    continuousOn_const.add (hslope.mul (continuousOn_const.sub
      (hdenominator.inv₀ (fun point hp => (hdenominatorPositive point hp).ne'))))
  have hresponsePositive (point : X) (hp : point ∈ region) :
      0 < normSquareResponse (profileLapse scale) (height point) (normSq point) :=
    normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) _ _ (hnonnegative point hp)
  have hfactor : ContinuousOn (fun point =>
      ((logarithmicSlope (profileLapse scale) (height point) + 4) /
        normSquareResponse (profileLapse scale) (height point) (normSq point)) *
          rawCoordinateFluxWeight scale hscale (matrix point) (prescribed point) (covector point) ^ 2)
      region :=
    ((hslope.add continuousOn_const).div hresponse
      (fun point hp => (hresponsePositive point hp).ne')).mul (hweight.pow 2)
  refine ⟨hheight, hweight, ?_⟩
  apply continuousOn_pi.mpr
  intro row
  apply continuousOn_pi.mpr
  intro column
  have hentry := (tensorEntryMap row column).continuous.comp_continuousOn hmatrix
  have hrow := (EuclideanSpace.proj (𝕜 := ℝ) row).continuous.comp_continuousOn hraised
  have hcolumn := (EuclideanSpace.proj (𝕜 := ℝ) column).continuous.comp_continuousOn hraised
  simpa only [rawCoordinatePrincipal, height, normSq, raised, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using!
      hentry.sub (hfactor.mul (hrow.mul hcolumn))

theorem rawCoordinateFluxWeight_pos (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (hpositive : matrix.PosDef) (prescribed : ℝ)
    (covector : SpatialPoint) :
    0 < rawCoordinateFluxWeight scale hscale matrix prescribed covector := by
  have hnorm : 0 ≤ inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
    rw [← positiveMatrixFrame_norm_sq matrix hpositive.posSemidef]
    positivity
  unfold rawCoordinateFluxWeight normSquareFluxWeight
  exact div_pos (profileLapse_pos scale _)
    (Real.sqrt_pos.mpr (by positivity))

end JSPPenrose.CoupledWarp
