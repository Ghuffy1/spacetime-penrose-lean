import JSPPenrose.CollarTimeScalingDifferential
import JSPPenrose.OutwardCollarCoordinateMetric
import JSPPenrose.CollarLeafRestriction

/-!
The normal derivative of the actual outward-normalized tangential metric
contains the native conformal derivative. Quadratic mixed time-change
terms have zero derivative at the initial leaf.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem outwardCoordinateMetric_tangent_entry (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) (center : S)
    (coordinate : SurfacePoint) (time : ℝ) (first second : Fin 2) :
    let point := (chartAt SurfacePoint center).symm coordinate
    let weight := fun point => -(lapse (point, 0))⁻¹
    let leftVector := EmbeddedSurface.surfaceCoordinateVector center first point
    let rightVector := EmbeddedSurface.surfaceCoordinateVector center second point
    outwardCoordinateMetric surface data center lapse factor hlapse hpositive
      (CollarCoordinates.leafInclusion time coordinate) first.succ second.succ =
      lapse (point, time * weight point) ^ 2 *
        (time * mvfderiv (I := 𝓡 2) weight point leftVector) *
        (time * mvfderiv (I := 𝓡 2) weight point rightVector) +
      Real.exp (2 * factor (point, time * weight point)) *
        surface.inducedMetric data point leftVector rightVector := by
  let point := (chartAt SurfacePoint center).symm coordinate
  let weight : S → ℝ := fun point => -(lapse (point, 0))⁻¹
  have hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight :=
    ((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀ (fun point => hpositive (point, 0))).neg
  have hnonzero : ∀ point, weight point ≠ 0 :=
    fun point => neg_ne_zero.mpr (inv_ne_zero (hpositive (point, 0)))
  have hpoint : coordinatePoint center (CollarCoordinates.leafInclusion time coordinate) = (point, time) := by
    have hp : BoundaryModel.projection (CollarCoordinates.leafInclusion time coordinate) = coordinate := by
      ext i
      rw [BoundaryModel.projection_apply, CollarCoordinates.leafInclusion_succ]
    simp only [coordinatePoint, hp, CollarCoordinates.leafInclusion_zero]
    rfl
  change metricForm surface data lapse factor
      (outwardTimeScaling lapse hlapse hpositive
        (coordinatePoint center (CollarCoordinates.leafInclusion time coordinate)))
      (mfderiv model model (outwardTimeScaling lapse hlapse hpositive)
        (coordinatePoint center (CollarCoordinates.leafInclusion time coordinate))
        (coordinateFrame center (coordinatePoint center (CollarCoordinates.leafInclusion time coordinate)) first.succ))
      (mfderiv model model (outwardTimeScaling lapse hlapse hpositive)
        (coordinatePoint center (CollarCoordinates.leafInclusion time coordinate))
        (coordinateFrame center (coordinatePoint center (CollarCoordinates.leafInclusion time coordinate)) second.succ)) = _
  rw [hpoint]
  change metricForm surface data lapse factor (timeScaling weight hweight hnonzero (point, time))
    (mfderiv model model (timeScaling weight hweight hnonzero) (point, time)
      (EmbeddedSurface.surfaceCoordinateVector center first point, 0))
    (mfderiv model model (timeScaling weight hweight hnonzero) (point, time)
      (EmbeddedSurface.surfaceCoordinateVector center second point, 0)) = _
  rw [timeScaling_differential, timeScaling_differential, timeScaling_apply, metricForm_apply]
  simp only [mul_zero, zero_add]
  rfl

theorem outwardCoordinateMetric_normal_derivative (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (_hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (hfactorZero : ∀ point, factor (point, 0) = 0)
    (hevolution : ∀ point, HasDerivAt (fun time => factor (point, time))
      (-lapse (point, 0) * coefficient (point, 0)) 0)
    (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (first second : Fin 2) :
    deriv (fun time => outwardCoordinateMetric surface data center lapse factor hlapse hpositive
      (CollarCoordinates.leafInclusion time coordinate) first.succ second.succ) 0 =
        2 * coefficient ((chartAt SurfacePoint center).symm coordinate, 0) *
          surface.surfaceChartMetric data center coordinate first second := by
  let point := (chartAt SurfacePoint center).symm coordinate
  let weight : S → ℝ := fun point => -(lapse (point, 0))⁻¹
  let leftVector := EmbeddedSurface.surfaceCoordinateVector center first point
  let rightVector := EmbeddedSurface.surfaceCoordinateVector center second point
  let leftValue := mvfderiv (I := 𝓡 2) weight point leftVector
  let rightValue := mvfderiv (I := 𝓡 2) weight point rightVector
  have htime : HasDerivAt (fun time : ℝ => time * weight point) (weight point) 0 := by
    simpa only [one_mul] using! (hasDerivAt_id (0 : ℝ)).mul_const (weight point)
  have hlapseTime : DifferentiableAt ℝ (fun time : ℝ => lapse (point, time * weight point)) 0 := by
    have hmap : ContMDiff 𝓘(ℝ, ℝ) model ∞ (fun time : ℝ => (point, time * weight point)) :=
      contMDiff_const.prodMk (contMDiff_id.mul contMDiff_const)
    exact (contMDiff_iff_contDiff.mp (hlapse.comp hmap)).differentiable (by simp) 0
  have hquadratic := (hlapseTime.hasDerivAt.pow 2).mul
    ((hasDerivAt_id (0 : ℝ)).mul_const leftValue)
  have hnormalTerm := hquadratic.mul ((hasDerivAt_id (0 : ℝ)).mul_const rightValue)
  have hfactorTime := (hevolution point).comp_of_eq (0 : ℝ) htime (by simp)
  have hfactorDerivative : (-lapse (point, 0) * coefficient (point, 0)) * weight point =
      coefficient (point, 0) := by
    dsimp only [weight]
    field_simp [hpositive (point, 0)]
  have hexponential := (hfactorTime.const_mul 2).exp
  have hsum := hnormalTerm.add (hexponential.mul_const
    (surface.inducedMetric data point leftVector rightVector))
  have hidentity : (fun time => outwardCoordinateMetric surface data center lapse factor hlapse hpositive
      (CollarCoordinates.leafInclusion time coordinate) first.succ second.succ) =
      (fun time => lapse (point, time * weight point) ^ 2 * (time * leftValue) * (time * rightValue) +
        Real.exp (2 * factor (point, time * weight point)) *
          surface.inducedMetric data point leftVector rightVector) := by
    funext time
    exact outwardCoordinateMetric_tangent_entry surface data lapse factor hlapse hpositive
      center coordinate time first second
  rw [hidentity]
  have hresult := hsum.deriv
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, zero_mul, mul_zero,
    add_zero, zero_add, hfactorZero, Real.exp_zero,
    one_mul, hfactorDerivative] at hresult
  erw [hresult]
  exact congrArg (fun value : ℝ => 2 * coefficient (point, 0) * value)
    (surface.surfaceChartMetric_apply data center hcoordinate first second).symm

end

end JSPPenrose.ProductCollar
