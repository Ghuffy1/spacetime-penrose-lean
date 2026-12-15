module

public import JSPPenrose.ReflectedTangentialCoefficient
public import JSPPenrose.UpperJointFluxDerivative
public import JSPPenrose.MetricProfilePrincipal
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Actual upper joint-flux derivatives determine the continuous normal recovery data. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection

def upperJointFluxPrincipal (normal : SpatialIndex)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint :=
  (fderivWithin ℝ flux (closedUpperHalfSpace normal ×ˢ univ)
    (point, gradient scalar point)).comp (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint)

def upperJointFluxSpatial (normal : SpatialIndex)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (scalar : SpatialPoint → ℝ) (direction : SpatialIndex) (point : SpatialPoint) : SpatialPoint :=
  fderivWithin ℝ flux (closedUpperHalfSpace normal ×ˢ univ)
    (point, gradient scalar point) (spatialDirection direction, 0)

def upperJointFluxResidual (normal : SpatialIndex)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (scalar source : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  -source point - ∑ direction, upperJointFluxSpatial normal flux scalar direction point direction

theorem upperJointFluxPrincipal_eq (normal : SpatialIndex)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : 0 < point normal) :
    upperJointFluxPrincipal normal flux scalar point = jointFluxPrincipal flux scalar point := by
  rw [upperJointFluxPrincipal, fderivWithin_of_mem_nhds]
  · rfl
  · exact prod_mem_nhds (closedUpperHalfSpace_mem_nhds normal hpoint) univ_mem

theorem upperJointFluxSpatial_eq (normal : SpatialIndex)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : 0 < point normal) (direction : SpatialIndex) :
    upperJointFluxSpatial normal flux scalar direction point = jointFluxSpatial flux scalar direction point := by
  rw [upperJointFluxSpatial, fderivWithin_of_mem_nhds]
  · rfl
  · exact prod_mem_nhds (closedUpperHalfSpace_mem_nhds normal hpoint) univ_mem

theorem upperJointFlux_fields_continuous
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball base radius))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal, ∀ slope : SpatialPoint,
      ContDiffWithinAt ℝ 1 flux (closedUpperHalfSpace normal ×ˢ univ) (point, slope))
    (source : SpatialPoint → ℝ)
    (hsource : ContinuousOn source (ball base radius ∩ closedUpperHalfSpace normal)) :
    ContinuousOn (upperJointFluxPrincipal normal flux scalar)
        (ball base radius ∩ closedUpperHalfSpace normal) ∧
      (∀ direction, ContinuousOn (upperJointFluxSpatial normal flux scalar direction)
        (ball base radius ∩ closedUpperHalfSpace normal)) ∧
      ContinuousOn (upperJointFluxResidual normal flux scalar source)
        (ball base radius ∩ closedUpperHalfSpace normal) := by
  let upper := ball base radius ∩ closedUpperHalfSpace normal
  let target := closedUpperHalfSpace normal ×ˢ (univ : Set SpatialPoint)
  have hunique : UniqueDiffOn ℝ target :=
    (uniqueDiffOn_closedUpperHalfSpace normal).prod uniqueDiffOn_univ
  have hgradient : ContinuousOn (gradient scalar) (ball base radius) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hderivative : ContinuousOn
      (fun point => fderivWithin ℝ flux target (point, gradient scalar point)) upper := by
    intro point hpoint
    have hwithin := (hflux point hpoint (gradient scalar point)).fderivWithin_right hunique
      (m := 0) (by norm_num) ⟨hpoint.2, mem_univ _⟩
    exact hwithin.continuousWithinAt.comp (f := fun y => (y, gradient scalar y)) (s := upper)
      (continuousWithinAt_id.prodMk ((hgradient point hpoint.1).mono inter_subset_left))
      (fun _ hother => ⟨hother.2, mem_univ _⟩)
  have hprincipal : ContinuousOn (upperJointFluxPrincipal normal flux scalar) upper :=
    hderivative.clm_comp continuousOn_const
  have hspatial (direction : SpatialIndex) :
      ContinuousOn (upperJointFluxSpatial normal flux scalar direction) upper :=
    hderivative.clm_apply continuousOn_const
  refine ⟨hprincipal, hspatial, hsource.neg.sub ?_⟩
  apply continuousOn_finsetSum Finset.univ
  intro direction _
  exact (EuclideanSpace.proj direction).continuous.comp_continuousOn (hspatial direction)

theorem upperJointFluxPrincipal_apply_eq_slope_derivative
    (normal : SpatialIndex) (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (scalar : SpatialPoint → ℝ) {point : SpatialPoint} (hpoint : 0 ≤ point normal)
    (hflux : ContDiffWithinAt ℝ 1 flux (closedUpperHalfSpace normal ×ˢ univ)
      (point, gradient scalar point)) :
    upperJointFluxPrincipal normal flux scalar point =
      fderiv ℝ (fun slope => flux (point, slope)) (gradient scalar point) := by
  have hmaps : ∀ᶠ slope in 𝓝 (gradient scalar point),
      (point, slope) ∈ closedUpperHalfSpace normal ×ˢ (univ : Set SpatialPoint) :=
    Eventually.of_forall fun _ => ⟨hpoint, mem_univ _⟩
  have hchain := (hflux.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp_hasFDerivAt
    (gradient scalar point) (hasFDerivAt_prodMk_right point (gradient scalar point)) hmaps
  exact hchain.fderiv.symm

end
end JSPPenrose.VectorWeakChain
