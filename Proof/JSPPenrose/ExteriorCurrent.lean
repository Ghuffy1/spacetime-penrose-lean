import JSPPenrose.ExteriorRayStrength

/-! A divergence controlling the coordinate Hessian of the first field and the gradient of the second field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable (D : Parameters) (U : Fields)

def Parameters.reference := (factor D.n D.hn (flat 0))⁻¹

def Parameters.current (y : SpatialPoint) : CartesianPoint :=
  coordinateFlux (D.A U) (W U.f) y +
    (D.reference * U.z y) • coordinateFlux (D.B U) U.z y

def Parameters.principalError (y : SpatialPoint) :=
  ∑ i, ∑ j, tensorPartialDerivative i (D.A U) y i j * grad (W U.f) y j

def Parameters.cost (y : SpatialPoint) :=
  |D.secondRhs U y| + ‖grad U.z y‖^2 + ‖hess U.f y‖^2

def Parameters.charge (y : SpatialPoint) :=
  D.cost U y + (‖y‖ * ‖D.current U y‖)^2

variable {D U} {x : SpatialPoint}

theorem current_regular (h : D.Solves U x)
    (ha : ContDiffAt ℝ 1 (D.A U) x) (hb : ContDiffAt ℝ 1 (D.B U) x) :
    ContDiffAt ℝ 1 (D.current U) x :=
  (coordinateFlux_contDiffAt_one ha (W_C2 h.first)).add
    ((contDiffAt_const.mul (h.second.of_le (by norm_num))).smul
      (coordinateFlux_contDiffAt_one hb h.second))

theorem div_add {V W : SpatialPoint → CartesianPoint}
    (hv : DifferentiableAt ℝ V x) (hw : DifferentiableAt ℝ W x) :
    spatialDivergence (fun y => V y + W y) x = spatialDivergence V x + spatialDivergence W x := by
  simp only [spatialDivergence,fderiv_fun_add hv hw,add_apply,Pi.add_apply,
    Finset.sum_add_distrib]

theorem current_trace (h : D.Solves U x)
    (ha : ContDiffAt ℝ 1 (D.A U) x) (hb : ContDiffAt ℝ 1 (D.B U) x) :
    spatialDivergence (D.current U) x =
      L (D.A U) (W U.f) x + D.principalError U x +
      (D.reference * pair (D.B U x) (grad U.z x) (grad U.z x) +
        D.reference * U.z x * D.secondRhs U x) := by
  have hz := h.second.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fun y => D.reference * U.z y) x := hz.const_mul _
  have hv := (coordinateFlux_contDiffAt_one ha (W_C2 h.first)).differentiableAt one_ne_zero
  have hu := (coordinateFlux_contDiffAt_one hb h.second).differentiableAt one_ne_zero
  have hw : DifferentiableAt ℝ (fun y => (D.reference * U.z y) • coordinateFlux (D.B U) U.z y) x :=
    hd.smul hu
  unfold Parameters.current
  rw [div_add hv hw,coordinateFlux_divergence ha (W_C2 h.first),
    spatialDivergence_smul hd hu,h.divergence,← L_eq]
  refine congrArg₂ (·+·) rfl (congrArg₂ (·+·) ?_ rfl)
  simp only [coordinateFlux,pair,grad,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : partialDerivative i (fun y => D.reference * U.z y) x =
      D.reference * partialD i U.z x := grad_const_mul hz _ _
  rw [eq]
  apply Finset.sum_congr rfl
  intro j _
  ring

end JSPPenrose.FixedProfileJet.Exterior
