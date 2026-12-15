module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.C1JointFluxNondivergence
public import JSPPenrose.DirichletNormalRecovery

/-! One-sided C2 follows from tangential C1 and the actual C1 joint-flux equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans

theorem upper_joint_flux_nondivergence_of_C1
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hweakHessian : ∀ direction, HasWeakGradOn (openUpperHalfBall normal base radius)
      (partialD direction scalar) (fun column => hessian direction column))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux
      (openUpperHalfBall normal base radius ×ˢ (univ : Set SpatialPoint)))
    (hfluxMem : MemLp (fun point => flux (point, gradient scalar point)) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (principalBound : ℝ)
    (hprincipalBound : ∀ point ∈ openUpperHalfBall normal base radius,
      ‖jointFluxPrincipal flux scalar point‖ ≤ principalBound)
    (hspatialMem : ∀ direction, MemLp (jointFluxSpatial flux scalar direction) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (source : SpatialPoint → ℝ)
    (hsource : LocallyIntegrableOn source (openUpperHalfBall normal base radius) volume)
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn (openUpperHalfBall normal base radius) test →
      (∫ point in openUpperHalfBall normal base radius,
        inner ℝ (flux (point, gradient scalar point)) (gradient test point)) =
          ∫ point in openUpperHalfBall normal base radius, source point * test point) :
    ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base radius),
      (∑ row, ∑ column,
        (upperJointFluxPrincipal normal flux scalar point (spatialDirection column)) row *
          hessian column row point) = upperJointFluxResidual normal flux scalar source point := by
  let region : Opens SpatialPoint :=
    ⟨openUpperHalfBall normal base radius, isOpen_openUpperHalfBall normal base radius⟩
  have h := joint_flux_nondivergence_of_C1 region scalar hscalar hessian hweakHessian
    flux hflux hfluxMem principalBound hprincipalBound hspatialMem source hsource hweak
  filter_upwards [h, ae_restrict_mem region.isOpen.measurableSet] with point heq hpoint
  simpa only [upperJointFluxPrincipal_eq normal flux scalar hpoint.2,
    upperJointFluxResidual, upperJointFluxSpatial_eq normal flux scalar hpoint.2] using heq

theorem contDiffOn_two_upper_of_C1_joint_flux
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 < radius) (innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius)
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball base radius))
    (hgradient : MemLp (gradient scalar) 2 (volume.restrict (ball base radius)))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hweakHessian : ∀ direction, HasWeakGradOn (ball base radius)
      (partialD direction scalar) (fun column => hessian direction column))
    (htangential : ∀ direction, direction ≠ normal →
      ContDiffOn ℝ 1 (partialD direction scalar) (ball base radius))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal, ∀ slope : SpatialPoint,
      ContDiffWithinAt ℝ 1 flux (closedUpperHalfSpace normal ×ˢ univ) (point, slope))
    (hfluxMem : MemLp (fun point => flux (point, gradient scalar point)) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (principalBound : ℝ)
    (hprincipalBound : ∀ point ∈ openUpperHalfBall normal base radius,
      ‖jointFluxPrincipal flux scalar point‖ ≤ principalBound)
    (hspatialMem : ∀ direction, MemLp (jointFluxSpatial flux scalar direction) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (source : SpatialPoint → ℝ)
    (hsource : ContinuousOn source (ball base radius ∩ closedUpperHalfSpace normal))
    (hpositive : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal,
      0 < (upperJointFluxPrincipal normal flux scalar point (spatialDirection normal)) normal)
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn (openUpperHalfBall normal base radius) test →
      (∫ point in openUpperHalfBall normal base radius,
        inner ℝ (flux (point, gradient scalar point)) (gradient test point)) =
          ∫ point in openUpperHalfBall normal base radius, source point * test point) :
    ContDiffOn ℝ 2 scalar (closedBall base innerRadius ∩ closedUpperHalfSpace normal) := by
  let upper : Opens SpatialPoint :=
    ⟨openUpperHalfBall normal base radius, isOpen_openUpperHalfBall normal base radius⟩
  let upperHessian := fun direction column => ((Lp.memLp (hessian direction column)).mono_measure
    (Measure.restrict_mono_set volume (show (upper : Set SpatialPoint) ⊆ ball base radius from inter_subset_left))).toLp (hessian direction column)
  have hupperHessian (direction column : SpatialIndex) :
      (upperHessian direction column : SpatialPoint → ℝ)
        =ᵐ[volume.restrict upper] hessian direction column :=
    ((Lp.memLp (hessian direction column)).mono_measure
      (Measure.restrict_mono_set volume (show (upper : Set SpatialPoint) ⊆ ball base radius from inter_subset_left))).coeFn_toLp
  have hupperWeak (direction : SpatialIndex) : HasWeakGradOn (upper : Set SpatialPoint) (partialD direction scalar)
      (fun column => upperHessian direction column) :=
    ((hweakHessian direction).mono inter_subset_left).congr_ae EventuallyEq.rfl
      (fun column => (hupperHessian direction column).symm)
  have hupperFlux : ContDiffOn ℝ 1 flux (upper ×ˢ (univ : Set SpatialPoint)) := by
    intro pair hpair
    exact ((hflux pair.1 ⟨hpair.1.1, (show 0 < pair.1 normal from hpair.1.2).le⟩ pair.2).contDiffAt
      (prod_mem_nhds (closedUpperHalfSpace_mem_nhds normal hpair.1.2) univ_mem)).contDiffWithinAt
  have hupperSource : LocallyIntegrableOn source upper volume :=
    (hsource.mono (show (upper : Set SpatialPoint) ⊆ ball base radius ∩ closedUpperHalfSpace normal from fun point hp => ⟨hp.1, (show 0 < point normal from hp.2).le⟩)).locallyIntegrableOn upper.isOpen.measurableSet
  have hequation := upper_joint_flux_nondivergence_of_C1 normal base radius scalar
    (hscalar.mono inter_subset_left) upperHessian hupperWeak flux hupperFlux hfluxMem
    principalBound hprincipalBound hspatialMem source hupperSource hweak
  have hequationOriginal : ∀ᵐ point ∂volume.restrict upper,
      (∑ row, ∑ column,
        (upperJointFluxPrincipal normal flux scalar point (spatialDirection column)) row *
          hessian column row point) = upperJointFluxResidual normal flux scalar source point := by
    filter_upwards [hequation,
      ae_all_iff.mpr (fun direction => ae_all_iff.mpr (hupperHessian direction))]
        with point heq hentries
    simpa only [hentries] using heq
  obtain ⟨hprincipalContinuous, _hspatialContinuous, hresidualContinuous⟩ :=
    upperJointFlux_fields_continuous normal base radius scalar hscalar flux hflux source hsource
  have hfirst (row : SpatialIndex) : MemLp (partialD row scalar) 2
      (volume.restrict (ball base radius)) := by
    simpa only [gradient_coordinate_apply] using! hgradient.eval_piLp row
  have hprincipalEntry (row column : SpatialIndex) : ContinuousOn
      (fun point => (upperJointFluxPrincipal normal flux scalar point (spatialDirection column)) row)
      (ball base radius ∩ closedUpperHalfSpace normal) :=
    (EuclideanSpace.proj row).continuous.comp_continuousOn
      (hprincipalContinuous.clm_apply continuousOn_const)
  exact contDiffOn_two_upper_of_nondivergence normal base hbase radius hradius innerRadius
    hinner hradii scalar hscalar (fun row column point => hessian row column point)
    hfirst (fun row column => Lp.memLp (hessian row column)) hweakHessian htangential
    (fun row column point => (upperJointFluxPrincipal normal flux scalar point
      (spatialDirection column)) row)
    (upperJointFluxResidual normal flux scalar source) hprincipalEntry
    hresidualContinuous hpositive hequationOriginal

end

end JSPPenrose.VectorWeakChain
