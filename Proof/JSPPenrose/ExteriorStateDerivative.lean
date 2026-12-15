import JSPPenrose.ExteriorEquations

/-! The derivative of the coefficient state only uses the first metric and second-field derivatives and the Hessian of the first field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} {U : Fields} {x : SpatialPoint}

theorem Parameters.Solves.state_C1 (h : D.Solves U x) : ContDiffAt ℝ 1 U.state x := by
  have reg : ContDiffAt ℝ 1 (grad U.f) x := by
    apply contDiffAt_pi.mpr
    intro i
    exact (h.first.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  exact (h.metric.of_le (by simp)).prodMk ((h.second.of_le (by norm_num)).prodMk reg)

theorem Parameters.Solves.state_derivative (h : D.Solves U x) (k : SpatialIndex) :
    fderiv ℝ U.state x (spatialDirection k) =
      (fderiv ℝ U.g x (spatialDirection k),grad U.z x k,hess U.f x k) := by
  have hg := h.metric.differentiableAt (by simp)
  have hz := h.second.differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (grad U.f) x := h.state_C1.snd.snd.differentiableAt one_ne_zero
  have eq : fderiv ℝ U.state x = (fderiv ℝ U.g x).prod
      ((fderiv ℝ U.z x).prod (fderiv ℝ (grad U.f) x)) :=
    (hg.hasFDerivAt.prodMk (hz.hasFDerivAt.prodMk hp.hasFDerivAt)).fderiv
  rw [eq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change (fderiv ℝ (grad U.f) x (spatialDirection k)) i = _
  exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection k)) (fderiv_apply hp i).symm

theorem Parameters.Solves.state_chain (h : D.Solves U x) {T : State → ℝ}
    (ht : DifferentiableAt ℝ T (U.state x)) (k : SpatialIndex) :
    partialD k (T ∘ U.state) x =
      fderiv ℝ T (U.state x) (fderiv ℝ U.g x (spatialDirection k),grad U.z x k,hess U.f x k) := by
  change fderiv ℝ (T ∘ U.state) x (spatialDirection k) = _
  rw [fderiv_comp x ht (h.state_C1.differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply,h.state_derivative]

theorem Parameters.Solves.tensor_chain (h : D.Solves U x) {T : State → CovariantTensor}
    (ht : DifferentiableAt ℝ T (U.state x)) (k : SpatialIndex) :
    tensorPartialDerivative k (T ∘ U.state) x =
      fderiv ℝ T (U.state x) (fderiv ℝ U.g x (spatialDirection k),grad U.z x k,hess U.f x k) := by
  have hs := h.state_C1.differentiableAt one_ne_zero
  rw [tensorPartialDerivative_eq_fderiv (ht.comp x hs),fderiv_comp x ht hs,
    ContinuousLinearMap.comp_apply,h.state_derivative]

end JSPPenrose.FixedProfileJet.Exterior
