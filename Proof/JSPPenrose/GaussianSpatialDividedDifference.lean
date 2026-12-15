import JSPPenrose.SmoothDividedDifference
import JSPPenrose.CollarLeafRestriction

/-!
A genuine spatial tensor difference that vanishes on the Gaussian seam
has a smooth quotient by the normal coordinate.
-/

namespace JSPPenrose.CollarCoordinates

noncomputable section

open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def gaussianSpatialDividedDifference (difference : SpatialPoint → F) : SpatialPoint → F :=
  fun point => CollarConstraint.smoothDividedDifference
    (fun time spatial => difference (leafInclusion time spatial)) (point 0) (BoundaryModel.projection point)

theorem gaussianCoordinates_inverse (point : SpatialPoint) :
    leafInclusion (point 0) (BoundaryModel.projection point) = point := by
  ext index
  refine Fin.cases ?_ (fun index => ?_) index
  · exact leafInclusion_zero _ _
  · simpa only [leafInclusion_succ] using BoundaryModel.projection_apply point index

theorem gaussianUncurryLeafInclusion_contDiff :
    ContDiff ℝ ∞ (fun pair : ℝ × SurfacePoint => leafInclusion pair.1 pair.2) :=
  (BoundaryModel.inclusion.contDiff.comp contDiff_snd).add (contDiff_fst.smul contDiff_const)

set_option maxHeartbeats 650000 in
theorem gaussianSpatialDividedDifference_contDiff (difference : SpatialPoint → F)
    (hsmooth : ContDiff ℝ ∞ difference) :
    ContDiff ℝ ∞ (gaussianSpatialDividedDifference difference) := by
  have hproduct := hsmooth.comp gaussianUncurryLeafInclusion_contDiff
  have hquotient := CollarConstraint.smoothDividedDifference_smooth
    (fun time spatial => difference (leafInclusion time spatial)) hproduct
  have hp : ContDiff ℝ ∞ (fun x : SpatialPoint => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff
  have hm : ContDiff ℝ ∞ (fun x : SpatialPoint => (x 0, BoundaryModel.projection x)) :=
    hp.prodMk BoundaryModel.projection.contDiff
  have h := hquotient.comp hm
  exact h

theorem gaussianSpatialDividedDifference_identity (difference : SpatialPoint → F)
    (hsmooth : ContDiff ℝ ∞ difference) (hzero : ∀ point, difference (leafInclusion 0 point) = 0)
    (point : SpatialPoint) :
    (point 0) • gaussianSpatialDividedDifference difference point = difference point := by
  have hproduct := hsmooth.comp gaussianUncurryLeafInclusion_contDiff
  have h := CollarConstraint.time_smul_smoothDividedDifference_of_zero
    (fun time spatial => difference (leafInclusion time spatial)) hproduct hzero
    (point 0) (BoundaryModel.projection point)
  simpa only [gaussianSpatialDividedDifference, gaussianCoordinates_inverse] using h

theorem gaussianSpatialDividedDifference_seam (difference : SpatialPoint → F)
    (point : SurfacePoint) :
    gaussianSpatialDividedDifference difference (leafInclusion 0 point) =
      deriv (fun time => difference (leafInclusion time point)) 0 := by
  have hprojection : BoundaryModel.projection (leafInclusion 0 point) = point := by
    ext index
    rw [BoundaryModel.projection_apply, leafInclusion_succ]
  simp only [gaussianSpatialDividedDifference, leafInclusion_zero, hprojection,
    CollarConstraint.smoothDividedDifference_zero]

end

end JSPPenrose.CollarCoordinates
