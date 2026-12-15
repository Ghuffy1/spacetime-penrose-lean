import JSPPenrose.ContractedCapillary
import JSPPenrose.LocalCordesContinuity

/-! The metric calibrated at the center gives a strict Cordes inequality without a small-slope hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CoupledWarp
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open CompactFlatHessian

theorem capillary_defect_at_center (n : ℝ) (hn : 0 < n) (g : TensorField)
    (Z u : SpatialPoint → ℝ) (p : SpatialPoint) (hg : g p = 1) :
    principalDefect (capillaryPrincipal n hn g Z u p) < 1 := by
  have hp : (g p).PosDef := by rw [hg]; exact Matrix.PosDef.one
  let c := rawCoordinateAxialCoefficient n hn (g p)⁻¹ (Z p) (gradient u p)
  have hc : 0 < c ∧ c ≤ 1 := rawCoordinateAxialCoefficient_bounds n hn _ hp.inv _ _
  let v := gradient u p
  let F := (logarithmicSlope (profileLapse n) (rawCoordinateHeight n hn (g p)⁻¹ (Z p) v) + 4) /
    normSquareResponse (profileLapse n) (rawCoordinateHeight n hn (g p)⁻¹ (Z p) v)
      (inner ℝ v (Elliptic.matrixCLM (g p)⁻¹ v)) *
    rawCoordinateFluxWeight n hn (g p)⁻¹ (Z p) v ^ 2
  have act : Elliptic.matrixCLM (g p)⁻¹ v = v := by
    rw [hg, inv_one, Elliptic.matrixCLM, map_one]
    rfl
  have corr : F * ‖v‖ ^ 2 = 1 - c := by
    have h := rawCoordinatePrincipal_correction n hn _ hp.inv (Z p) v
    change F * inner ℝ v (Elliptic.matrixCLM (g p)⁻¹ v) = 1 - c at h
    rwa [act, real_inner_self_eq_norm_sq] at h
  have ent (i j : SpatialIndex) :
      (capillaryPrincipal n hn g Z u p i j - (1:CovariantTensor) i j)^2 =
        F^2 * v i^2 * v j^2 := by
    change (((g p)⁻¹ - F • Matrix.vecMulVec (Elliptic.matrixCLM (g p)⁻¹ v).ofLp
      (Elliptic.matrixCLM (g p)⁻¹ v).ofLp) i j - (1:CovariantTensor) i j)^2 = _
    rw [act,hg,inv_one,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    ring
  unfold principalDefect
  simp_rw [ent,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_mul,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  have h : (1-c)^2 < 1 := by nlinarith [hc.1,hc.2]
  rw [← corr] at h
  convert h using 1
  ring

end JSPPenrose.CoupledWarp
