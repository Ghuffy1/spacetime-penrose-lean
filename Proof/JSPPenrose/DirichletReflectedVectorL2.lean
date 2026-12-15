module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.DirichletForcingApproximation
public import JSPPenrose.ReflectedScalarWeakSolution

/-! Upper L2 vector data and bounded principal fields give the reflected L2 equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section
set_option maxHeartbeats 1200000

open NonlinearEvans Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity NeumannReflection

theorem dirichletReflectedVector_memLp
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (field : SpatialPoint → SpatialPoint)
    (hfield : MemLp field 2 (volume.restrict (ball base radius ∩ upperHalfSpace normal))) :
    MemLp (dirichletReflectedVector normal field) 2 (volume.restrict (ball base radius)) := by
  have hcomponent (row : SpatialIndex) :
      MemLp (fun point => dirichletReflectedVector normal field point row) 2
        (volume.restrict (ball base radius)) :=
    memLp_signedExtension_on_ball normal (-reflectionSign normal row) radius base hbase
      (hfield.eval_piLp row)
  let classes := fun row => (hcomponent row).toLp (fun point => dirichletReflectedVector normal field point row)
  have hclasses (row : SpatialIndex) : (classes row : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] fun point => dirichletReflectedVector normal field point row :=
    (hcomponent row).coeFn_toLp
  apply (Lp.memLp (vectorOfClasses classes)).ae_eq
  filter_upwards [vectorOfClasses_ae classes, ae_all_iff.mpr hclasses] with point hvector hpoint
  rw [hvector]
  ext row
  exact hpoint row

theorem linear_reflected_flux_memLp
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : ContinuousOn coefficient (ball base radius))
    (bound : ℝ) (hbound : ∀ point ∈ ball base radius, ‖coefficient point‖ ≤ bound)
    (hessian : SpatialIndex → L2D (ball base radius))
    (source : SpatialPoint → SpatialPoint)
    (hsource : MemLp source 2 (volume.restrict (ball base radius ∩ upperHalfSpace normal))) :
    MemLp (fun point => coefficient point (vectorOfClasses hessian point) +
      dirichletReflectedVector normal source point) 2 (volume.restrict (ball base radius)) := by
  have hproduct : MemLp (fun point => coefficient point (vectorOfClasses hessian point)) 2
      (volume.restrict (ball base radius)) := by
    apply (Lp.memLp (vectorOfClasses hessian)).of_le_mul (c := bound)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hcoefficient.aestronglyMeasurable isOpen_ball.measurableSet).prodMk
          (Lp.memLp (vectorOfClasses hessian)).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    exact ((coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbound point hpoint) (norm_nonneg _))
  exact hproduct.add (dirichletReflectedVector_memLp normal base hbase radius source hsource)

end

end JSPPenrose.CompactFlatHessian
