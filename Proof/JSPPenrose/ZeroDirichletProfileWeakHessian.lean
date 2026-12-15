module

public import JSPPenrose.ZeroDirichletProfileC1Witness
public import JSPPenrose.StrongMonotoneDerivative
public import JSPPenrose.DirichletProfileParity
public import JSPPenrose.ReflectedProfilePrincipalBounds
public import JSPPenrose.CoordinateWeakHessian
public import JSPPenrose.NonlinearFluxH2
public import JSPPenrose.ArtificialDirichletWeakReflection

/-! The retained nonlinear equation gives the same Dirichlet representative an L2 weak Hessian. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp.ZeroDirichletProfileC1Witness

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans ManifoldMixedGraph.ArtificialDirichlet

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ}
  {graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)} {sourceBound slopeBound : ℝ}

theorem elliptic_slope_derivative_eq
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    {point : SpatialPoint} (hpoint : point ∈ ball base (radius / 8)) :
    fderiv ℝ (witness.toZeroDirichletProfileWeakData.ellipticFlux point)
      (gradient witness.representative point) =
    fderiv ℝ (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point)
      (gradient witness.representative point) := by
  have hbound := witness.representative_gradient_bound point hpoint
  have hnear : ∀ᶠ slope : SpatialPoint in 𝓝 (gradient witness.representative point),
      ‖slope‖ < slopeBound + 1 :=
    (isOpen_lt continuous_norm (continuous_const (y := slopeBound + 1))).mem_nhds (hbound.trans_lt (lt_add_one _))
  have hagree : witness.toZeroDirichletProfileWeakData.ellipticFlux point
      =ᶠ[𝓝 (gradient witness.representative point)]
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point := by
    filter_upwards [hnear] with slope hslope
    exact metricProfileEllipticExtension_eq scale hscale _ _ _ (slopeBound + 1)
      (by linarith [witness.slopeBound_nonneg]) point slope hslope.le
  exact hagree.fderiv_eq

theorem actual_principal_coercive
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (hradius : 0 < radius) {point : SpatialPoint} (hpoint : point ∈ ball base (radius / 8))
    (vector : SpatialPoint) :
    witness.monotonicity * ‖vector‖ ^ 2 ≤ inner ℝ
      (fderiv ℝ (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point)
        (gradient witness.representative point) vector) vector := by
  have hwhole : point ∈ closedBall base radius :=
    ball_subset_closedBall ((ball_subset_ball (by linarith : radius / 8 ≤ radius)) hpoint)
  have hderivative := hasFDerivAt_metricProfileEllipticExtension scale hscale
    (fun other => positiveMatrixFrame (reflectedMatrix normal matrix other))
    (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1)
    point (gradient witness.representative point)
  have h := JSPPenrose.HasFDerivAt.coercive_of_strongly_monotone hderivative
    witness.monotonicity (witness.elliptic_monotone point hwhole) vector
  rw [← hderivative.fderiv] at h
  rw [← witness.elliptic_slope_derivative_eq hpoint]
  exact h

def reflectedPrincipal
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  fderiv ℝ (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point)
    (gradient witness.representative point)

theorem reflectedPrincipal_symmetric
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound) (point : SpatialPoint) :
    (witness.reflectedPrincipal point).IsSymmetric := by
  rw [reflectedPrincipal, dirichletReflectedProfileFlux, (hasFDerivAt_metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame (reflectedMatrix normal matrix other))
    (evenExtension normal density) (evenExtension normal prescribed) 0 point
    (gradient witness.representative point)).fderiv]
  exact metricProfileSlopeDerivative_symmetric scale hscale _ _ _ 0 point _

theorem reflectedPrincipal_coercive
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (hradius : 0 < radius) {point : SpatialPoint} (hpoint : point ∈ ball base (radius / 8))
    (vector : SpatialPoint) :
    witness.monotonicity * ‖vector‖ ^ 2 ≤ inner ℝ (witness.reflectedPrincipal point vector) vector :=
  witness.actual_principal_coercive hradius hpoint vector

theorem reflectedPrincipal_norm_le
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound) (point : SpatialPoint) :
    ‖witness.reflectedPrincipal point‖ ≤ witness.vectorLip := by
  have hlipschitz : LipschitzWith (⟨witness.vectorLip, witness.vectorLip_nonneg⟩ : ℝ≥0)
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0 point) := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    simpa only [dist_eq_norm, NNReal.coe_mk] using! witness.flux_lipschitz point first second
  exact norm_fderiv_le_of_lipschitz ℝ hlipschitz

theorem exists_weak_hessian
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (innerRadius : ℝ) (hinner : 0 < innerRadius) (hradii : innerRadius < radius / 8) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball base innerRadius),
      (∀ row, HasWeakGradOn (ball base innerRadius) (partialD row witness.representative)
        (fun direction => hessian row direction)) ∧
      (∀ row, MemLp (partialD row witness.representative) 2
        (volume.restrict (ball base innerRadius))) ∧
      ∀ row direction, MemLp (hessian row direction : SpatialPoint → ℝ) 2
        (volume.restrict (ball base innerRadius)) := by
  have hradius : 0 < radius := by linarith
  let domain := ball base radius
  let flux := witness.toZeroDirichletProfileWeakData.ellipticFlux
  have hflux : Measurable (Function.uncurry flux) := witness.elliptic_continuous.measurable
  have hzero (point : SpatialPoint) :
      metricProfileEllipticExtension scale hscale
        (fun y => positiveMatrixFrame (reflectedMatrix normal matrix y))
        (evenExtension normal density) (evenExtension normal prescribed) (slopeBound + 1) point 0 = 0 :=
    metricProfileEllipticExtension_zero scale hscale _ _ _ (slopeBound + 1) point
  have hfluxLp (current : H1amb domain) :
      MemLp (fun point => flux point (vectorOfClasses (fun index => current index.succ) point))
        2 (volume.restrict domain) := by
    have hmeasurable : AEStronglyMeasurable (fun point => flux point (vectorOfClasses (fun index => current index.succ) point)) (volume.restrict domain) := (hflux.comp (measurable_id.prodMk
      (Lp.stronglyMeasurable (vectorOfClasses (fun index => current index.succ))).measurable)).aestronglyMeasurable
    apply (Lp.memLp (vectorOfClasses (fun index => current index.succ))).of_le_mul
      (c := witness.ellipticLip) hmeasurable
    exact Eventually.of_forall fun point => by
      simpa only [hzero, sub_zero] using!
        witness.elliptic_lipschitz point (vectorOfClasses (fun index => current index.succ) point) 0
  let fluxClasses := fun index => ((hfluxLp witness.extension).eval_piLp index).toLp
    (fun point => flux point (vectorOfClasses (fun index => witness.extension index.succ) point) index)
  have hfluxClasses (index : SpatialIndex) : (fluxClasses index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict domain]
        fun point => flux point (vectorOfClasses (fun index => witness.extension index.succ) point) index :=
    ((hfluxLp witness.extension).eval_piLp index).coeFn_toLp
  have htestEquation (test : SpatialPoint → ℝ) (htest : IsTestFn domain test) :
      (∑ index, ∫ point in domain, fluxClasses index point * partialD index test point) =
        ∫ point in domain, witness.forcing point * test point := by
    have hterm (index : SpatialIndex) : IntegrableOn
        (fun point => fluxClasses index point * partialD index test point) domain volume :=
      (Lp.memLp (fluxClasses index)).integrable_mul (htest.memLp_partialD index)
    calc
      _ = ∫ point in domain, ∑ index : SpatialIndex, fluxClasses index point * partialD index test point :=
        (integral_finsetSum _ (fun index _ => hterm index)).symm
      _ = ∫ point in domain, inner ℝ
          (flux point (vectorOfClasses (fun index => witness.extension index.succ) point))
            (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hfluxClasses] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := witness.toZeroDirichletProfileWeakData.elliptic_weak_equation test htest
  have hcompletedEquation (test : H01 domain) :
      (∫ point in domain, inner ℝ
        (flux point (vectorOfClasses (fun index => witness.extension index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb domain) index.succ) point)) =
          inner ℝ witness.forcing ((test : H1amb domain) 0) := by
    have h := flux_identity_on_H01_of_tests fluxClasses witness.forcing htestEquation test.property
    rw [← vectorOfClasses_inner, L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [vectorOfClasses_ae fluxClasses, ae_all_iff.mpr hfluxClasses]
      with point hvector hclasses
    rw [hvector]
    congr 1
    ext index
    exact (hclasses index).symm
  have hsecond : ∀ compact : Set SpatialPoint, IsCompact compact → compact ⊆ domain →
      ∀ direction index : SpatialIndex, ∃ derivative : L2D compact,
        HasWeakDerivOn compact direction
          (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet
            (witness.extension index.succ))) derivative := by
    intro compact hcompact hinside
    exact exists_second_weak_derivatives_of_nonlinear_flux base radius flux
      witness.monotonicity witness.ellipticLip witness.spatialLip witness.monotonicity_pos
      witness.ellipticLip_nonneg witness.spatialLip_nonneg
      (fun point _ => hzero point) witness.elliptic_monotone
      (fun point _ => witness.elliptic_lipschitz point)
      (fun first _ second _ => witness.toZeroDirichletProfileWeakData.elliptic_flux_spatial first second)
      (fun current => (hfluxLp current).aestronglyMeasurable) witness.extension
      witness.extension_mem witness.forcing hcompletedEquation hcompact hinside
  obtain ⟨hessian, hweak⟩ := exists_weak_hessian_on_inner_ball base radius innerRadius
    hinner (by linarith) witness.extension hsecond
  have hpartial (row : SpatialIndex) : (fun point => partialD row witness.representative point)
      =ᵐ[volume.restrict (ball base innerRadius)] (witness.extension row.succ : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii.le)
      (witness.representative_derivative row)
  refine ⟨hessian, ?_, ?_, fun row direction => Lp.memLp (hessian row direction)⟩
  · intro row
    exact (hweak row).congr_ae (hpartial row).symm (fun _ => Filter.EventuallyEq.rfl)
  · intro row
    have hsmall : ball base innerRadius ⊆ domain := ball_subset_ball (by linarith)
    have hmem : MemLp (witness.extension row.succ : SpatialPoint → ℝ) 2
        (volume.restrict (ball base innerRadius)) :=
      MemLp.mono_measure (Measure.restrict_mono_set volume hsmall) (Lp.memLp (witness.extension row.succ))
    exact hmem.ae_eq (hpartial row).symm

theorem gradient_reflection
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (hbase : base normal = 0) {point : SpatialPoint} (hpoint : point ∈ ball base (radius / 8)) :
    gradient witness.representative point =
      -reflection normal (gradient witness.representative (reflection normal point)) := by
  have hreflected : reflection normal point ∈ ball base (radius / 8) := by
    simpa only [mem_ball, reflection_dist_center normal base hbase] using hpoint
  have h := gradient_reflection_of_signed_C1 normal base hbase (radius / 8) (-1)
    witness.representative witness.representative_C1
    (fun other hother => by
      simpa only [Function.comp_apply, neg_one_mul] using witness.representative_odd other hother)
    hreflected
  simpa only [reflection_involutive, neg_one_smul] using h

theorem exists_weak_hessian_with_parity
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (hbase : base normal = 0) (innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius / 8) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball base innerRadius),
      (∀ row, HasWeakGradOn (ball base innerRadius) (partialD row witness.representative)
        (fun direction => hessian row direction)) ∧
      (∀ row, MemLp (partialD row witness.representative) 2
        (volume.restrict (ball base innerRadius))) ∧
      (∀ row direction, MemLp (hessian row direction : SpatialPoint → ℝ) 2
        (volume.restrict (ball base innerRadius))) ∧
      (∀ tangent, tangent ≠ normal → ∀ direction,
        (hessian tangent direction : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
            -reflectionSign normal direction * hessian tangent direction (reflection normal point)) ∧
      ∀ tangent, tangent ≠ normal →
        (fun point => WithLp.toLp 2 (fun direction => hessian tangent direction point))
          =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
            -reflection normal (WithLp.toLp 2
              (fun direction => hessian tangent direction (reflection normal point))) := by
  obtain ⟨hessian, hweak, hpartial, hhessian⟩ := witness.exists_weak_hessian innerRadius hinner hradii
  have hparity (tangent : SpatialIndex) (htangent : tangent ≠ normal) :
      ∀ direction, (hessian tangent direction : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
          -reflectionSign normal direction * hessian tangent direction (reflection normal point) := by
    have hodd : (partialD tangent witness.representative) ∘ reflection normal
        =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
          -partialD tangent witness.representative point := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
      exact tangential_partial_odd_of_C1 normal tangent htangent base hbase (radius / 8)
        witness.representative witness.representative_C1 witness.representative_odd
        ((ball_subset_ball hradii.le) hpoint)
    exact weak_gradient_parity_of_odd_value normal base hbase innerRadius
      (partialD tangent witness.representative) (fun direction => hessian tangent direction)
      (hpartial tangent) (hhessian tangent) (hweak tangent) hodd
  refine ⟨hessian, hweak, hpartial, hhessian, hparity, ?_⟩
  intro tangent htangent
  filter_upwards [ae_all_iff.mpr (hparity tangent htangent)] with point hpoint
  apply PiLp.ext
  intro direction
  simpa only [PiLp.toLp_apply, PiLp.neg_apply, reflection_apply, neg_mul] using hpoint direction


end

end JSPPenrose.CoupledWarp.ZeroDirichletProfileC1Witness
