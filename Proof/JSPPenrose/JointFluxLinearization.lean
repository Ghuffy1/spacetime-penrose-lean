module

public import JSPPenrose.JointGradientWeakGraph
public import JSPPenrose.WeakHessianSymmetry
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! A smooth joint flux yields the linear equation for each actual first derivative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Embedding EllipticPdes.Sobolev EllipticPdes.Regularity

def jointFluxPrincipal (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint :=
  (fderiv ℝ flux (point, gradient scalar point)).comp
    (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint)

def jointFluxSpatial (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (scalar : SpatialPoint → ℝ) (direction : SpatialIndex) (point : SpatialPoint) : SpatialPoint :=
  fderiv ℝ flux (point, gradient scalar point) (spatialDirection direction, 0)

private theorem scalar_gradient_dual (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    gradCLM (fun index point => gradient scalar point index) point = fderiv ℝ scalar point := by
  ext vector
  rw [gradCLM_apply]
  have hvector : (WithLp.toLp 2 (fun index => gradient scalar point index) : SpatialPoint) =
      gradient scalar point := by ext index; rfl
  rw [hvector]
  exact inner_gradient_left (f := scalar) (x := point) (y := vector)

theorem linear_equation_of_joint_flux
    (region : Opens SpatialPoint) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar region)
    (rows : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hrows : ∀ index, HasWeakFDerivOn region
      (fun point => gradient scalar point index) (rows index) volume)
    (target : Opens (SpatialPoint × SpatialPoint))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux target)
    (compact : Set (SpatialPoint × SpatialPoint)) (hcompact : IsCompact compact)
    (hcompactTarget : compact ⊆ target)
    (himage : ∀ point ∈ region, (point, gradient scalar point) ∈ compact)
    (source : SpatialPoint → ℝ) (hsource : LocallyIntegrableOn source region volume)
    (hweak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∑ row : SpatialIndex, ∫ point,
        flux (point, gradient scalar point) row * partialD row test point) =
          ∫ point, source point * test point)
    (direction : SpatialIndex) :
    ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∫ point, inner ℝ
        (jointFluxPrincipal flux scalar point
            (WithLp.toLp 2 (fun index => rows direction point (spatialDirection index))) +
          jointFluxSpatial flux scalar direction point + source point • spatialDirection direction)
        (gradient test point)) = 0 := by
  have hjoint := joint_gradient_hasWeakFDerivOn region scalar rows hrows
  let derivative (row : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
    (fderiv ℝ (fun pair => flux pair row) (point, gradient scalar point)).comp
      ((ContinuousLinearMap.id ℝ SpatialPoint).prod
        (∑ index : SpatialIndex, (rows index point).smulRight (spatialDirection index)))
  have hcomponent (row : SpatialIndex) : HasWeakFDerivOn region
      (fun point => flux (point, gradient scalar point) row) (derivative row) volume := by
    apply comp_of_compact_image hjoint target (fun pair => flux pair row)
      ((contDiffOn_piLp 2).mp hflux row)
      compact hcompact hcompactTarget himage
  have hfirst : HasWeakFDerivOn region scalar
      (gradCLM (fun index point => gradient scalar point index)) volume := by
    rw [show gradCLM (fun index point => gradient scalar point index) = fderiv ℝ scalar from
      funext (scalar_gradient_dual scalar)]
    exact hasWeakFDerivOn_fderiv hscalar
  have hsymmetry : ∀ᵐ point ∂volume.restrict region, ∀ row : SpatialIndex,
      rows row point (spatialDirection direction) = rows direction point (spatialDirection row) :=
    ae_all_iff.mpr fun row => weak_hessian_symmetry region scalar
      (fun index point => gradient scalar point index) rows hfirst hrows row direction
  have hsplit : (fun point => WithLp.toLp 2 (fun row => derivative row point (spatialDirection direction)))
      =ᵐ[volume.restrict region] fun point =>
        jointFluxPrincipal flux scalar point
            (WithLp.toLp 2 (fun index => rows direction point (spatialDirection index))) +
          jointFluxSpatial flux scalar direction point := by
    filter_upwards [hsymmetry, ae_restrict_mem region.isOpen.measurableSet] with point hsymmetry hpoint
    have hdifferentiable := (hflux.contDiffAt
      (target.isOpen.mem_nhds (hcompactTarget (himage point hpoint)))).differentiableAt one_ne_zero
    have hentry (row : SpatialIndex) :
        fderiv ℝ (fun pair => flux pair row) (point, gradient scalar point) =
          (EuclideanSpace.proj row).comp (fderiv ℝ flux (point, gradient scalar point)) := by
      let project : SpatialPoint →L[ℝ] ℝ := EuclideanSpace.proj row
      exact ((project.hasFDerivAt.comp _ hdifferentiable.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).fderiv
    have hvector : (∑ index : SpatialIndex,
        (rows index point).smulRight (spatialDirection index)) (spatialDirection direction) =
        WithLp.toLp 2 (fun index => rows direction point (spatialDirection index)) := by
      ext index
      calc
        _ = rows index point (spatialDirection direction) := by
          simp [spatialDirection, EuclideanSpace.single, Pi.single_apply]
        _ = _ := hsymmetry index
    ext row
    change derivative row point (spatialDirection direction) = _
    dsimp only [derivative]
    rw [ContinuousLinearMap.comp_apply, hentry,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, hvector]
    change (fderiv ℝ flux (point, gradient scalar point)
      (spatialDirection direction, WithLp.toLp 2 (fun index =>
        rows direction point (spatialDirection index)))) row = _
    have hpair : (spatialDirection direction, WithLp.toLp 2 (fun index =>
        rows direction point (spatialDirection index))) =
        (0, WithLp.toLp 2 (fun index => rows direction point (spatialDirection index))) +
          (spatialDirection direction, 0) := by ext <;> simp
    change (fderiv ℝ flux (point, gradient scalar point)
      (spatialDirection direction, WithLp.toLp 2 (fun index =>
        rows direction point (spatialDirection index)))) row =
        (fderiv ℝ flux (point, gradient scalar point)
          (0, WithLp.toLp 2 (fun index => rows direction point (spatialDirection index))) +
          fderiv ℝ flux (point, gradient scalar point) (spatialDirection direction, 0)) row
    exact congrArg (fun vector : SpatialPoint => vector row)
      ((congrArg (fderiv ℝ flux (point, gradient scalar point)) hpair).trans (map_add _ _ _))
  intro test htest htestCompact htestSupport
  have hequation := differentiated_weak_flux_vector_equation region
    (fun row point => flux (point, gradient scalar point) row) derivative hcomponent
    source hsource hweak direction test htest htestCompact htestSupport
  have hsplitWhole : ∀ᵐ point ∂volume,
      inner ℝ
          (jointFluxPrincipal flux scalar point
              (WithLp.toLp 2 (fun index => rows direction point (spatialDirection index))) +
            jointFluxSpatial flux scalar direction point + source point • spatialDirection direction)
          (gradient test point) =
        inner ℝ ((WithLp.toLp 2 (fun row => derivative row point (spatialDirection direction)) : SpatialPoint) +
          source point • spatialDirection direction) (gradient test point) := by
    have hin : ∀ᵐ point ∂volume, point ∈ region →
        (WithLp.toLp 2 (fun row => derivative row point (spatialDirection direction)) : SpatialPoint) =
          jointFluxPrincipal flux scalar point
              (WithLp.toLp 2 (fun index => rows direction point (spatialDirection index))) +
            jointFluxSpatial flux scalar direction point := (ae_restrict_iff' region.isOpen.measurableSet).mp hsplit
    filter_upwards [hin] with point hpoint
    by_cases hmem : point ∈ region
    · rw [hpoint hmem]
    · have hzero : fderiv ℝ test point = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hmem (htestSupport h))
      simp only [gradient, hzero, map_zero, inner_zero_right]
  exact (integral_congr_ae hsplitWhole).trans hequation

end

end JSPPenrose.VectorWeakChain
