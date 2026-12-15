module

public import JSPPenrose.DirichletProfileC1Witness
public import JSPPenrose.DirichletProfilePrincipal
public import JSPPenrose.StrongMonotoneDerivative
public import JSPPenrose.ReflectedHolderFields

/-! The retained Dirichlet principal has the same coercivity and bounds as the nonlinear flux. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp.DirichletProfileC1Witness

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace
open EllipticPdes.Sobolev NeumannReflection ViscousJangReflection

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ} {viscosity : ℝ}
  {graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)} {sourceBound : ℝ}

def reflectedPrincipal
    (witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  fderiv ℝ (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point)
    (gradient witness.representative point)

theorem reflectedPrincipal_symmetric
    (witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound) (point : SpatialPoint) :
    (witness.reflectedPrincipal point).IsSymmetric := by
  rw [reflectedPrincipal, dirichletReflectedProfileFlux, (hasFDerivAt_metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame (reflectedMatrix normal matrix other))
    (evenExtension normal density) (evenExtension normal prescribed) viscosity point
    (gradient witness.representative point)).fderiv]
  exact metricProfileSlopeDerivative_symmetric scale hscale _ _ _ viscosity point _

theorem reflectedPrincipal_coercive
    (witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound) (point vector : SpatialPoint) :
    witness.monotonicity * ‖vector‖ ^ 2 ≤ inner ℝ (witness.reflectedPrincipal point vector) vector := by
  have hderivative := hasFDerivAt_metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame (reflectedMatrix normal matrix other))
    (evenExtension normal density) (evenExtension normal prescribed) viscosity point
    (gradient witness.representative point)
  have h := JSPPenrose.HasFDerivAt.coercive_of_strongly_monotone hderivative
    witness.monotonicity (witness.flux_monotone point) vector
  rw [reflectedPrincipal, dirichletReflectedProfileFlux, hderivative.fderiv]
  exact h

theorem reflectedPrincipal_norm_le
    (witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound) (point : SpatialPoint) :
    ‖witness.reflectedPrincipal point‖ ≤ witness.vectorLip := by
  have hlipschitz : LipschitzWith (⟨witness.vectorLip, witness.vectorLip_nonneg⟩ : ℝ≥0)
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point) := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    simpa only [dist_eq_norm, NNReal.coe_mk] using! witness.flux_lipschitz point first second
  exact norm_fderiv_le_of_lipschitz ℝ hlipschitz

end

end JSPPenrose.CoupledWarp.DirichletProfileC1Witness
