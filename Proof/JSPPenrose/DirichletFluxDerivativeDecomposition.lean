module

public import JSPPenrose.ReflectedTangentialFluxEquation
public import JSPPenrose.DirichletForcingApproximation

/-! The reflected flux derivative splits into a principal Hessian term and spatial forcing. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.NonlinearEvans

theorem dirichletReflectedVector_add
    (normal : SpatialIndex) (first second : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    CompactFlatHessian.dirichletReflectedVector normal (fun other => first other + second other) point =
      CompactFlatHessian.dirichletReflectedVector normal first point +
        CompactFlatHessian.dirichletReflectedVector normal second point := by
  ext row
  by_cases hpoint : 0 ≤ point normal
  · simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply, PiLp.add_apply,
      signedExtension_of_nonneg normal _ _ hpoint]
  · simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply, PiLp.add_apply,
      signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), mul_add]

theorem odd_forcing_direction_reflection
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (forcing upperForcing : SpatialPoint → ℝ)
    (hupper : forcing =ᵐ[volume.restrict (ball base radius ∩ upperHalfSpace normal)] upperForcing)
    (hodd : forcing ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => -forcing point) :
    (fun point => forcing point • spatialDirection direction)
      =ᵐ[volume.restrict (ball base radius)]
        CompactFlatHessian.dirichletReflectedVector normal
          (fun point => upperForcing point • spatialDirection direction) := by
  have hregion : MeasurableSet (ball base radius ∩ upperHalfSpace normal) :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hupperGlobal := (ae_restrict_iff' hregion).mp hupper
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hnonezero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  have hreflectDirection : reflection normal (spatialDirection direction) = spatialDirection direction := by
    ext row
    by_cases hrow : row = direction
    · subst row
      simp [spatialDirection, reflection_apply, reflectionSign, hdirection]
    · simp [spatialDirection, reflection_apply, hrow]
  filter_upwards [ae_restrict_of_ae hupperGlobal,
    hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hupperGlobal), hodd,
    ae_restrict_mem isOpen_ball.measurableSet, ae_restrict_of_ae hnonezero]
    with point hupperPoint hupperReflected hoddPoint hball hnonzero
  by_cases hpositive : 0 ≤ point normal
  · have hmember : point ∈ ball base radius ∩ upperHalfSpace normal :=
      ⟨hball, lt_of_le_of_ne hpositive (Ne.symm hnonzero)⟩
    rw [hupperPoint hmember]
    ext row
    simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply,
      signedExtension_of_nonneg normal _ _ hpositive]
  · have hnegative : point normal < 0 := lt_of_not_ge hpositive
    have hreflectedBall : reflection normal point ∈ ball base radius := by
      simpa only [mem_ball, reflection_dist_center normal base hbase] using hball
    have hmember : reflection normal point ∈ ball base radius ∩ upperHalfSpace normal := by
      refine ⟨hreflectedBall, ?_⟩
      change 0 < (reflection normal point) normal
      rw [reflection_apply_normal]
      exact neg_pos.mpr hnegative
    have hscalar : forcing point = -upperForcing (reflection normal point) := by
      have h := hupperReflected hmember
      change forcing (reflection normal point) = -forcing point at hoddPoint
      linarith
    have hvector : CompactFlatHessian.dirichletReflectedVector normal
        (fun other => upperForcing other • spatialDirection direction) point =
          -reflection normal (upperForcing (reflection normal point) • spatialDirection direction) := by
      ext row
      simp only [CompactFlatHessian.dirichletReflectedVector,
        signedExtension_of_neg normal _ _ hnegative, PiLp.toLp_apply,
        PiLp.neg_apply, reflection_apply, neg_mul]
    rw [hvector, map_smul, hreflectDirection, hscalar, neg_smul]

theorem signed_flux_derivative_decomposition
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (upperDerivative : SpatialIndex → L2D (ball base radius ∩ upperHalfSpace normal))
    (derivative : SpatialIndex → L2D (ball base radius))
    (hderivative : ∀ row, (derivative row : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal (-reflectionSign normal row)
        (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) (upperDerivative row)))
    (principal : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (upperHessian : SpatialPoint → SpatialPoint) (hessian : SpatialPoint → SpatialPoint)
    (spatial : SpatialPoint → SpatialPoint)
    (hupper : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      WithLp.toLp 2 (fun row => upperDerivative row point) =
        principal point (upperHessian point) + spatial point)
    (hhessianUpper : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      hessian point = upperHessian point)
    (hhessianParity : ∀ᵐ point ∂volume.restrict (ball base radius),
      hessian point = -reflection normal (hessian (reflection normal point))) :
    ∀ᵐ point ∂volume.restrict (ball base radius),
      vectorOfClasses derivative point =
        (if 0 ≤ point normal then principal point (hessian point) else
          -reflection normal (principal (reflection normal point) (-reflection normal (hessian point)))) +
            CompactFlatHessian.dirichletReflectedVector normal spatial point := by
  let region := ball base radius ∩ upperHalfSpace normal
  have hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hupperGlobal := (ae_restrict_iff' hregion).mp hupper
  have hhessianGlobal := (ae_restrict_iff' hregion).mp hhessianUpper
  have hnonezero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  have hzeroExtensions : ∀ᵐ point ∂volume, ∀ row,
      extendL2 hregion (upperDerivative row) point = region.indicator (upperDerivative row : SpatialPoint → ℝ) point :=
    ae_all_iff.mpr (fun row => coeFn_extendL2 hregion (upperDerivative row))
  filter_upwards [vectorOfClasses_ae derivative, ae_all_iff.mpr hderivative,
    ae_restrict_of_ae hupperGlobal, ae_restrict_of_ae hhessianGlobal,
    hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hupperGlobal),
    hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hhessianGlobal),
    ae_restrict_of_ae hzeroExtensions,
    hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hzeroExtensions),
    hhessianParity, ae_restrict_mem isOpen_ball.measurableSet, ae_restrict_of_ae hnonezero]
    with point hvector hderivativePoint hupperPoint hhessianPoint hupperReflected hhessianReflected
      hextended hextendedReflected hparity hball hnonzero
  by_cases hpositive : 0 ≤ point normal
  · have hmember : point ∈ region := ⟨hball, lt_of_le_of_ne hpositive (Ne.symm hnonzero)⟩
    have hcomponent (row : SpatialIndex) : derivative row point = upperDerivative row point := by
      rw [hderivativePoint row, signedExtension_of_nonneg normal _ _ hpositive,
        hextended row, indicator_of_mem hmember]
    have hresult := hupperPoint hmember
    have hderivativeUpper : vectorOfClasses derivative point =
        WithLp.toLp 2 (fun row => upperDerivative row point) := by
      rw [hvector]
      ext row
      exact hcomponent row
    have hspatialUpper : CompactFlatHessian.dirichletReflectedVector normal spatial point =
        spatial point := by
      ext row
      simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply,
        signedExtension_of_nonneg normal _ _ hpositive]
    rw [hderivativeUpper, if_pos hpositive, hspatialUpper, hhessianPoint hmember]
    exact hresult
  · have hnegative : point normal < 0 := lt_of_not_ge hpositive
    have hreflectedPositive : 0 < (reflection normal point) normal := by
      change 0 < (reflection normal point) normal
      rw [reflection_apply_normal]
      exact neg_pos.mpr hnegative
    have hreflectedBall : reflection normal point ∈ ball base radius := by
      simpa only [mem_ball, reflection_dist_center normal base hbase] using hball
    have hmember : reflection normal point ∈ region := ⟨hreflectedBall, hreflectedPositive⟩
    have hcomponent (row : SpatialIndex) : derivative row point =
        -reflectionSign normal row * upperDerivative row (reflection normal point) := by
      rw [hderivativePoint row, signedExtension_of_neg normal _ _ hnegative,
        hextendedReflected row, indicator_of_mem hmember]
    have hinput : upperHessian (reflection normal point) = -reflection normal (hessian point) := by
      rw [← hhessianReflected hmember, hparity]
      simp only [map_neg, reflection_involutive, neg_neg]
    have hresult := hupperReflected hmember
    rw [hinput] at hresult
    have hresultReflected := congrArg (fun value : SpatialPoint => -reflection normal value) hresult
    rw [map_add, neg_add] at hresultReflected
    have hderivativeLower : vectorOfClasses derivative point =
        -reflection normal (WithLp.toLp 2 (fun row => upperDerivative row (reflection normal point))) := by
      rw [hvector]
      ext row
      simpa only [PiLp.toLp_apply, PiLp.neg_apply, reflection_apply, neg_mul] using hcomponent row
    have hspatialLower : CompactFlatHessian.dirichletReflectedVector normal spatial point =
        -reflection normal (spatial (reflection normal point)) := by
      ext row
      simp only [CompactFlatHessian.dirichletReflectedVector,
        signedExtension_of_neg normal _ _ hnegative, PiLp.toLp_apply,
        PiLp.neg_apply, reflection_apply, neg_mul]
    rw [hderivativeLower, if_neg hpositive, hspatialLower]
    exact hresultReflected

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
