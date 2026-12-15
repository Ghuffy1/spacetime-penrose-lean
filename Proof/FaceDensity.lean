import JSPPenrose.ConormalBoundaryGeometry
import JSPPenrose.ConormalBoundaryLoadIntegral

noncomputable section
open Manifold Matrix
open scoped Manifold Topology ContDiff
namespace JSPPenrose.ConormalBoundaryPatch

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem tangential_regularityMetric_on_face (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (x : SpatialPoint) (hx : x 0 = 0) :
    tangentialMetric (patch.regularityMetric data x) =
      tangentialMetric (BoundaryPoint.metricInBoundaryCoordinates patch.center data x) := by
  classical
  have hdir (i : Fin 2) :
      BoundaryShear.shearDerivative 0 patch.coefficient x (EuclideanSpace.single i.succ 1) =
        EuclideanSpace.single i.succ 1 := by
    simp [BoundaryShear.shearDerivative, hx, Ne.symm (Fin.succ_ne_zero i)]
  ext i j
  change BoundaryShear.pulledBackMetric _ _ _ _ i.succ j.succ = _
  rw [BoundaryShear.pulledBackMetric_apply, hdir, hdir,
    BoundaryShear.shearMap_fix_interface 0 patch.coefficient x hx]
  simp [PiLp.single_apply, tangentialMetric]

theorem weightedBoundaryLoad_base_of_normalized (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (load : M → ℝ)
    (hg : patch.regularityMetric data patch.base = 1) :
    patch.weightedBoundaryLoad data load patch.base = load patch.center.val := by
  have hface := patch.tangential_regularityMetric_on_face data patch.base patch.base_normal
  rw [hg] at hface
  have hone : tangentialMetric 1 = 1 := by
    ext i j
    simp [tangentialMetric, Matrix.one_apply]
  simp only [weightedBoundaryLoad, ← hface, hone, Matrix.det_one, Real.sqrt_one, one_mul]
  exact congrArg load ((extChartAt (𝓡∂ 3) patch.center.val).left_inv
    (mem_extChartAt_source (I := 𝓡∂ 3) patch.center.val))

end JSPPenrose.ConormalBoundaryPatch
