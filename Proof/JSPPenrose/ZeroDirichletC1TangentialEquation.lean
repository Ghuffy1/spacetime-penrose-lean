module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.ZeroDirichletProfileWeakHessian
public import JSPPenrose.DirichletTangentialLinearEquation
public import JSPPenrose.C1JointFluxSpatialL2
public import JSPPenrose.LocalC1JointFluxWeakDerivative

/-! The retained odd profile gives its tangential linear equation from C1 and its weak Hessian. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp.ZeroDirichletProfileC1Witness

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans ManifoldMixedGraph.ArtificialDirichlet VectorWeakChain

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ}
  {graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)} {sourceBound slopeBound : ℝ}

theorem tangential_linear_equation_of_C1
    (witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed graph sourceBound slopeBound)
    (hbase : base normal = 0) (innerRadius : ℝ) (hinner : 0 < innerRadius)
    (hradii : innerRadius < radius / 8)
    (hpositive : ∀ point ∈ ball base innerRadius ∩ upperHalfSpace normal, (matrix point).PosDef)
    (direction : SpatialIndex) (hdirection : direction ≠ normal)
    (hessian : SpatialIndex → SpatialIndex → L2D (ball base innerRadius))
    (hweakHessian : ∀ index, HasWeakGradOn (ball base innerRadius)
      (partialD index witness.representative) (fun row => hessian index row))
    (hhessianParity : (fun point => WithLp.toLp 2 (fun row => hessian direction row point))
      =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
        -reflection normal (WithLp.toLp 2 (fun row => hessian direction row (reflection normal point))))
    (hgradient : MemLp (gradient witness.representative) 2
      (volume.restrict (ball base innerRadius)))
    (hfluxSmooth : ContDiffOn ℝ 1
      (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
        (fun point => positiveMatrixFrame (matrix point)) density prescribed 0 pair.1 pair.2)
      ((ball base innerRadius ∩ upperHalfSpace normal) ×ˢ (univ : Set SpatialPoint))) :
    let upperFlux := fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
      (fun point => positiveMatrixFrame (matrix point)) density prescribed 0 pair.1 pair.2
    ∀ test : SpatialPoint → ℝ, IsTestFn (ball base innerRadius) test →
      (∫ point in ball base innerRadius, inner ℝ
        ((if 0 ≤ point normal then
            jointFluxPrincipal upperFlux witness.representative point
              (WithLp.toLp 2 (fun row => hessian direction row point))
          else -reflection normal
            (jointFluxPrincipal upperFlux witness.representative (reflection normal point)
              (-reflection normal (WithLp.toLp 2 (fun row => hessian direction row point))))) +
          CompactFlatHessian.dirichletReflectedVector normal
            (fun other => jointFluxSpatial upperFlux witness.representative direction other +
              witness.upper_forcing other • spatialDirection direction) point)
        (gradient test point)) = 0 := by
  let whole := ball base innerRadius
  let upper : Opens SpatialPoint := ⟨whole ∩ upperHalfSpace normal,
    isOpen_openUpperHalfBall normal base innerRadius⟩
  let upperFlux := fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
    (fun point => positiveMatrixFrame (matrix point)) density prescribed 0 pair.1 pair.2
  let reflectedFlux := dirichletReflectedProfileFlux normal scale hscale matrix density prescribed 0
  have hsmall : whole ⊆ ball base (radius / 8) := ball_subset_ball hradii.le
  have hwholeOuter : whole ⊆ ball base radius := ball_subset_ball (by linarith)
  have hC1 := witness.representative_C1.mono hsmall
  have hfluxUpper (point : SpatialPoint) (hpoint : 0 ≤ point normal) (vector : SpatialPoint) :
      reflectedFlux point vector = upperFlux (point, vector) := by
    have hm : reflectedMatrix normal matrix point = matrix point := by
      ext i j
      exact signedExtension_of_nonneg normal _ _ hpoint
    simp only [reflectedFlux, upperFlux, dirichletReflectedProfileFlux,
      metricViscousProfileFlux, hm, evenExtension,
      signedExtension_of_nonneg normal _ _ hpoint]
  have hzero (point : SpatialPoint) : reflectedFlux point 0 = 0 :=
    metricViscousProfileFlux_zero scale hscale _ _ _ 0 point
  have hupperGradient := hgradient.mono_measure (Measure.restrict_mono_set volume (show (upper : Set SpatialPoint) ⊆ ball base innerRadius from inter_subset_left))
  have hfluxMem : MemLp (fun point => reflectedFlux point (gradient witness.representative point)) 2
      (volume.restrict whole) := by
    apply hgradient.of_le_mul (c := witness.vectorLip)
    · exact (witness.flux_continuous.comp_continuousOn
        (continuousOn_id.prodMk ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
          (hC1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)))).aestronglyMeasurable
            isOpen_ball.measurableSet
    · exact Eventually.of_forall fun point => by
        simpa only [reflectedFlux, hzero, sub_zero, metricViscousProfileFlux_zero, dirichletReflectedProfileFlux] using!
          witness.flux_lipschitz point (gradient witness.representative point) 0
  have hupperFluxMem : MemLp (fun point => upperFlux (point, gradient witness.representative point)) 2
      (volume.restrict upper) := by
    apply (hfluxMem.mono_measure (Measure.restrict_mono_set volume (show (upper : Set SpatialPoint) ⊆ ball base innerRadius from inter_subset_left))).ae_eq
    filter_upwards [ae_restrict_mem upper.isOpen.measurableSet] with point hpoint
    exact hfluxUpper point (show 0 < point normal from hpoint.2).le _
  let fullClasses := fun row => (hfluxMem.eval_piLp row).toLp
    (fun point => reflectedFlux point (gradient witness.representative point) row)
  let upperHessian := fun index row => ((Lp.memLp (hessian index row)).mono_measure
    (Measure.restrict_mono_set volume (show (upper : Set SpatialPoint) ⊆ ball base innerRadius from inter_subset_left))).toLp (hessian index row)
  have hupperHessian (index row : SpatialIndex) : (upperHessian index row : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] hessian index row :=
    ((Lp.memLp (hessian index row)).mono_measure (Measure.restrict_mono_set volume (show (upper : Set SpatialPoint) ⊆ ball base innerRadius from inter_subset_left))).coeFn_toLp
  have hupperWeakHessian (index : SpatialIndex) : HasWeakGradOn (upper : Set SpatialPoint)
      (partialD index witness.representative) (fun row => upperHessian index row) :=
    ((hweakHessian index).mono inter_subset_left).congr_ae EventuallyEq.rfl
      (fun row => (hupperHessian index row).symm)
  have hprincipalBound (point : SpatialPoint) (hpoint : point ∈ upper) :
      ‖jointFluxPrincipal upperFlux witness.representative point‖ ≤ witness.vectorLip := by
    have hbaseFlux := hfluxSmooth.contDiffAt ((upper.isOpen.prod isOpen_univ).mem_nhds
      (show (point, gradient witness.representative point) ∈ (upper : Set SpatialPoint) ×ˢ univ from
        ⟨hpoint, mem_univ _⟩))
    have hpartial := (hbaseFlux.differentiableAt one_ne_zero).hasFDerivAt.comp
      (gradient witness.representative point)
      (hasFDerivAt_prodMk_right point (gradient witness.representative point))
    have hequal : jointFluxPrincipal upperFlux witness.representative point =
        fderiv ℝ (fun vector => upperFlux (point, vector)) (gradient witness.representative point) :=
      hpartial.fderiv.symm
    rw [hequal]
    apply norm_fderiv_le_of_lip' ℝ witness.vectorLip_nonneg
    exact Eventually.of_forall fun vector => by
      rw [← hfluxUpper point (show 0 < point normal from hpoint.2).le vector,
        ← hfluxUpper point (show 0 < point normal from hpoint.2).le (gradient witness.representative point)]
      exact witness.flux_lipschitz point vector (gradient witness.representative point)
  have hspatial (first : SpatialPoint) (hfirst : first ∈ upper)
      (second : SpatialPoint) (hsecond : second ∈ upper) (vector : SpatialPoint) :
      ‖upperFlux (first, vector) - upperFlux (second, vector)‖ ≤
        witness.spatialLip * ‖first - second‖ * ‖vector‖ := by
    rw [← hfluxUpper first (show 0 < first normal from hfirst.2).le vector, ← hfluxUpper second (show 0 < second normal from hsecond.2).le vector]
    exact witness.flux_spatial first second vector
  obtain ⟨upperClasses, upperDerivative, hupperClasses, hupperWeakDerivative, hupperDerivativeFormula⟩ :=
    local_joint_flux_weak_derivative_L2 upper witness.representative
      (hC1.mono inter_subset_left) upperHessian hupperWeakHessian upperFlux hfluxSmooth
      hupperFluxMem direction witness.vectorLip hprincipalBound
      (joint_flux_spatial_memLp_of_C1 upper witness.representative (hC1.mono inter_subset_left)
        upperFlux hfluxSmooth witness.spatialLip witness.spatialLip_nonneg hspatial hupperGradient direction)
  have hpreimage : reflection normal ⁻¹' whole = whole := by
    ext point
    simp only [whole, mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict whole) (volume.restrict whole) := by
    have h := (reflection normal).measurePreserving.restrict_preimage (s := whole) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hupperClassGlobal (row : SpatialIndex) :=
    (ae_restrict_iff' upper.isOpen.measurableSet).mp (hupperClasses row)
  have hfullSigned (row : SpatialIndex) : (fullClasses row : SpatialPoint → ℝ)
      =ᵐ[volume.restrict whole] signedExtension normal (-reflectionSign normal row)
        (extendL2 upper.isOpen.measurableSet (upperClasses row)) := by
    have hzero := coeFn_extendL2 upper.isOpen.measurableSet (upperClasses row)
    have hnonezero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using volume_interface normal
    filter_upwards [(hfluxMem.eval_piLp row).coeFn_toLp,
      ae_restrict_of_ae (hupperClassGlobal row),
      hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae (hupperClassGlobal row)),
      ae_restrict_of_ae hzero, hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hzero),
      ae_restrict_mem isOpen_ball.measurableSet, ae_restrict_of_ae hnonezero]
      with point hfull hupperPoint hupperReflected hzeroPoint hzeroReflected hpoint hnonzero
    rw [hfull]
    by_cases hpointNormal : 0 ≤ point normal
    · have hmember : point ∈ upper := ⟨hpoint, lt_of_le_of_ne hpointNormal (Ne.symm hnonzero)⟩
      rw [signedExtension_of_nonneg normal _ _ hpointNormal, hzeroPoint, indicator_of_mem hmember,
        hupperPoint hmember, hfluxUpper point hpointNormal]
    · have hnegative : point normal < 0 := lt_of_not_ge hpointNormal
      have hreflected : reflection normal point ∈ upper := by
        refine ⟨?_, ?_⟩
        · simpa only [whole, mem_ball, reflection_dist_center normal base hbase] using hpoint
        · change 0 < (reflection normal point) normal
          rw [reflection_apply_normal]
          exact neg_pos.mpr hnegative
      unfold reflectedFlux
      rw [signedExtension_of_neg normal _ _ hnegative, hzeroReflected, indicator_of_mem hreflected,
        hupperReflected hreflected, witness.gradient_reflection hbase (hsmall hpoint),
        dirichletReflectedProfileFlux_lower normal scale hscale matrix density prescribed 0
          point _ hnegative (hpositive _ hreflected)]
      simp only [upperFlux, PiLp.neg_apply, reflection_apply, neg_mul]
  let localForcing := ((Lp.memLp witness.forcing).mono_measure
    (Measure.restrict_mono_set volume hwholeOuter)).toLp witness.forcing
  have hlocalForcing : (localForcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict whole] witness.forcing :=
    ((Lp.memLp witness.forcing).mono_measure (Measure.restrict_mono_set volume hwholeOuter)).coeFn_toLp
  have hgradientValue : gradient witness.representative
      =ᵐ[volume.restrict whole] vectorOfClasses (fun row => witness.extension row.succ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hwholeOuter
        (vectorOfClasses_ae (fun row => witness.extension row.succ)),
      ae_all_iff.mpr (fun row => ae_restrict_of_ae_restrict_of_subset hsmall
        (witness.representative_derivative row))] with point hvector hrows
    rw [hvector]
    ext row
    exact (gradient_coordinate_apply witness.representative point row).trans (hrows row)
  have hfullWeak (test : SpatialPoint → ℝ) (htest : IsTestFn whole test) :
      (∑ row, ∫ point in whole, fullClasses row point * partialD row test point) =
        ∫ point in whole, localForcing point * test point := by
    have hterm (row : SpatialIndex) : IntegrableOn
        (fun point => fullClasses row point * partialD row test point) whole volume :=
      (Lp.memLp (fullClasses row)).integrable_mul (htest.memLp_partialD row)
    calc
      _ = ∫ point in whole, ∑ row, fullClasses row point * partialD row test point :=
        (integral_finsetSum _ (fun row _ => hterm row)).symm
      _ = ∫ point in whole, inner ℝ
          (reflectedFlux point (vectorOfClasses (fun row => witness.extension row.succ) point))
          (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr (fun row => (hfluxMem.eval_piLp row).coeFn_toLp),
          hgradientValue] with point hcomponents hgradientPoint
        rw [← hgradientPoint]
        simp only [PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply]
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun v : ℝ => v * partialD i test point) (hcomponents i)
      _ = ∫ point in whole, witness.forcing point * test point := by
        have hzeroLeft (point : SpatialPoint) (hpoint : point ∉ whole) :
            inner ℝ (reflectedFlux point (vectorOfClasses (fun row => witness.extension row.succ) point))
              (gradient test point) = 0 := by
          have hnot : point ∉ tsupport test := fun h => hpoint (htest.tsupport_subset h)
          simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, inner_zero_right]
        have hzeroRight (point : SpatialPoint) (hpoint : point ∉ whole) : witness.forcing point * test point = 0 := by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htest.tsupport_subset h)), mul_zero]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroLeft,
          setIntegral_eq_integral_of_forall_compl_eq_zero hzeroRight]
        have h := witness.weak_equation test (htest.mono hwholeOuter)
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hpoint => hzeroLeft point (fun h => hpoint (hwholeOuter h))),
          setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun point hpoint => hzeroRight point (fun h => hpoint (hwholeOuter h)))] at h
        exact h
      _ = _ := integral_congr_ae (hlocalForcing.symm.mono fun point hpoint => by dsimp only; rw [hpoint])
  have hlocalUpper : (localForcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] witness.upper_forcing :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hlocalForcing)
      (ae_restrict_of_ae_restrict_of_subset
        (inter_subset_inter_left _ hwholeOuter) witness.forcing_upper)
  have hlocalOdd : (localForcing : SpatialPoint → ℝ) ∘ reflection normal
      =ᵐ[volume.restrict whole] fun point => -localForcing point := by
    filter_upwards [hlocalForcing, hmeasure.quasiMeasurePreserving.ae_eq_comp hlocalForcing,
      ae_restrict_of_ae_restrict_of_subset hwholeOuter witness.forcing_odd]
      with point hpoint hreflected hodd
    change localForcing (reflection normal point) = -localForcing point
    change localForcing (reflection normal point) = witness.forcing (reflection normal point) at hreflected
    rw [hreflected, hpoint]
    exact hodd
  have hupperFormula : ∀ᵐ point ∂volume.restrict upper,
      vectorOfClasses upperDerivative point = jointFluxPrincipal upperFlux witness.representative point
        (WithLp.toLp 2 (fun row => hessian direction row point)) +
          jointFluxSpatial upperFlux witness.representative direction point := by
    filter_upwards [hupperDerivativeFormula, vectorOfClasses_ae (fun row => upperHessian direction row),
      ae_all_iff.mpr (hupperHessian direction)] with point hformula hvector hentries
    rw [hvector] at hformula
    simpa only [hentries] using hformula
  exact dirichlet_tangential_linear_equation normal direction hdirection base hbase innerRadius
    upperClasses upperDerivative hupperWeakDerivative fullClasses localForcing witness.upper_forcing
    hfullSigned hfullWeak hlocalUpper hlocalOdd (jointFluxPrincipal upperFlux witness.representative)
    (fun point => WithLp.toLp 2 (fun row => hessian direction row point))
    (jointFluxSpatial upperFlux witness.representative direction) hupperFormula hhessianParity

end

end JSPPenrose.CoupledWarp.ZeroDirichletProfileC1Witness
