module

public import JSPPenrose.ProfileDirichletReflection
public import JSPPenrose.FaceCenteredOddFlux
public import JSPPenrose.ArtificialDirichletWeakSolution
public import JSPPenrose.LocalW12Restriction
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The actual profile equation passes to the odd extension of its H01 graph. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet NonlinearEvans

private theorem signedExtension_congr_ae_on_face_ball
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius sign : ℝ)
    {first second : SpatialPoint → ℝ}
    (hequal : first =ᵐ[volume.restrict (ball base radius)] second) :
    signedExtension normal sign first =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal sign second := by
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  filter_upwards [hequal, hmeasure.quasiMeasurePreserving.ae_eq_comp hequal]
    with point hpoint hreflected
  by_cases hnormal : 0 ≤ point normal
  · simpa only [signedExtension_of_nonneg normal sign _ hnormal] using hpoint
  · simp only [signedExtension_of_neg normal sign _ (lt_of_not_ge hnormal)]
    exact congrArg (fun value : ℝ => sign * value) hreflected

theorem exists_odd_profile_weak_extension_with_forcing
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale) (matrix : SpatialPoint → CovariantTensor)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (vectorLip : ℝ) (hvectorLip : 0 ≤ vectorLip)
    (hcontinuous : Continuous (Function.uncurry
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity)))
    (hlipschitz : ∀ point first second,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second‖ ≤
          vectorLip * ‖first - second‖)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (metricViscousProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed viscosity point
              (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
            ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    let outer := ball base outerRadius ∩ upperHalfSpace normal
    let houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    ∃ extension : H1amb (ball base radius), ∃ extendedForcing : L2D (ball base radius),
      extension ∈ W12 (ball base radius) ∧
      ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        oddScalar normal (extendL2 houter (graph 0))) ∧
      (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)]
          oddGradient normal (fun index => extendL2 houter (graph index.succ)) direction) ∧
      (∀ᵐ point ∂volume.restrict (ball base radius), |extendedForcing point| ≤ sourceBound) ∧
      (extendedForcing =ᵐ[volume.restrict (ball base radius)]
        signedExtension normal (-1)
          (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) forcing)) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius,
          inner ℝ (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point
            (vectorOfClasses (fun index => extension index.succ) point)) (gradient test point)) =
              ∫ point in ball base radius, extendedForcing point * test point := by
  classical
  let outer := ball base outerRadius ∩ upperHalfSpace normal
  let upper := ball base radius ∩ upperHalfSpace normal
  let whole := ball base radius
  have houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hupper : MeasurableSet upper := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hsubset : upper ⊆ outer := inter_subset_inter_left _ (ball_subset_ball hradii)
  let originalFlux := metricViscousProfileFlux scale hscale
    (fun point => positiveMatrixFrame (matrix point)) density prescribed viscosity
  let reflectedFlux := dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity
  let derivative := fun (direction : SpatialIndex) => (extendL2 houter (graph direction.succ) : SpatialPoint → ℝ)
  let oddDerivative := oddGradient normal derivative
  have hreflectedZero (point : SpatialPoint) : reflectedFlux point 0 = 0 :=
    metricViscousProfileFlux_zero scale hscale _ _ _ viscosity point
  have hupperFlux (point : SpatialPoint) (hpoint : 0 ≤ point normal) (vector : SpatialPoint) :
      reflectedFlux point vector = originalFlux point vector := by
    have hmatrix : reflectedMatrix normal matrix point = matrix point := by
      ext i j
      exact signedExtension_of_nonneg normal _ _ hpoint
    simp only [reflectedFlux, originalFlux, dirichletReflectedProfileFlux, metricViscousProfileFlux,
      evenExtension, hmatrix, signedExtension_of_nonneg normal _ _ hpoint]
  have hgrowth (point vector : SpatialPoint) : ‖reflectedFlux point vector‖ ≤ vectorLip * ‖vector‖ := by
    have h : ‖reflectedFlux point vector - reflectedFlux point 0‖ ≤ vectorLip * ‖vector - 0‖ :=
      hlipschitz point vector 0
    simpa only [hreflectedZero point, sub_zero] using h
  have hvectorLp : MemLp (vectorOfClasses (fun index => graph index.succ)) 2
      (volume.restrict upper) :=
    (Lp.memLp (vectorOfClasses (fun index => graph index.succ))).mono_measure
      (Measure.restrict_mono hsubset le_rfl)
  have hfluxLp : MemLp
      (fun point => reflectedFlux point (vectorOfClasses (fun index => graph index.succ) point))
      2 (volume.restrict upper) := by
    apply hvectorLp.of_le_mul (c := vectorLip)
      ((hcontinuous.measurable.comp (measurable_id.prodMk
        (Lp.stronglyMeasurable (vectorOfClasses (fun index => graph index.succ))).measurable)).aestronglyMeasurable)
    exact Eventually.of_forall fun point => hgrowth point _
  have hcomponentLp (index : SpatialIndex) : MemLp
      (fun point => originalFlux point (vectorOfClasses (fun direction => graph direction.succ) point) index)
      2 (volume.restrict upper) := by
    apply (memLp_piLp_iff.mp hfluxLp index).ae_eq
    filter_upwards [ae_restrict_mem hupper] with point hpoint
    rw [hupperFlux point hpoint.2.le]
  let components := fun index => (hcomponentLp index).toLp
    (fun point => originalFlux point (vectorOfClasses (fun direction => graph direction.succ) point) index)
  have hcomponents (index : SpatialIndex) : (components index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper]
        fun point => originalFlux point (vectorOfClasses (fun direction => graph direction.succ) point) index :=
    (hcomponentLp index).coeFn_toLp
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn upper test) :
      (∑ index, ∫ point in upper, components index point * partialD index test point) =
        ∫ point in upper, forcing point * test point := by
    have hterm (index : SpatialIndex) : IntegrableOn
        (fun point => components index point * partialD index test point) upper volume :=
      (Lp.memLp (components index)).integrable_mul (htest.memLp_partialD index)
    calc
      _ = ∫ point in upper, ∑ index, components index point * partialD index test point :=
        (integral_finsetSum _ (fun index _ => hterm index)).symm
      _ = ∫ point in upper,
          inner ℝ (originalFlux point (vectorOfClasses (fun index => graph index.succ) point))
            (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := hequation test htest
  obtain ⟨wholeGraph, hwholeGraph, hwholeValue, hwholeDerivative⟩ :=
    oddExtension_mem_W12 houter hgraph normal
  let extension := localGraphRestriction MeasurableSet.univ whole wholeGraph
  have hextension : extension ∈ W12 whole :=
    localGraphRestriction_mem_W12 MeasurableSet.univ isOpen_ball.measurableSet (subset_univ _) wholeGraph hwholeGraph
  have hvalue : (extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
      oddScalar normal (extendL2 houter (graph 0)) :=
    (localGraphRestriction_ae MeasurableSet.univ isOpen_ball.measurableSet (subset_univ _) wholeGraph 0).trans
      (ae_restrict_of_ae hwholeValue)
  have hderivative (direction : SpatialIndex) : (extension direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict whole] oddDerivative direction :=
    (localGraphRestriction_ae MeasurableSet.univ isOpen_ball.measurableSet (subset_univ _) wholeGraph direction.succ).trans
      (ae_restrict_of_ae (hwholeDerivative direction))
  have hzeroExtendedFlux (index : SpatialIndex) :
      (extendL2 hupper (components index) : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
        fun point => originalFlux point (WithLp.toLp 2 (fun direction => derivative direction point)) index := by
    have hlocal := (ae_restrict_iff' hupper).mp (hcomponents index)
    have hvector := (ae_restrict_iff' houter).mp (vectorOfClasses_ae (fun index => graph index.succ))
    filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hupper (components index)),
      ae_restrict_of_ae hlocal, ae_restrict_of_ae hvector,
      ae_restrict_of_ae (ae_all_iff.mpr (fun direction : SpatialIndex => coeFn_extendL2 houter (graph direction.succ))),
      ae_restrict_mem isOpen_ball.measurableSet] with point hflux hlocalPoint hvectorPoint hgradient hpoint
    by_cases hmember : point ∈ upper
    · have houterMember := hsubset hmember
      have hgradientValue : WithLp.toLp 2 (fun direction => derivative direction point) =
          vectorOfClasses (fun direction => graph direction.succ) point := by
        rw [hvectorPoint houterMember]
        congr 1
        funext direction
        exact (hgradient direction).trans (indicator_of_mem houterMember _)
      rw [hflux, indicator_of_mem hmember, hlocalPoint hmember, hgradientValue]
    · have hnotOuter : point ∉ outer := by
        intro houterMember
        exact hmember ⟨hpoint, houterMember.2⟩
      have hgradientZero : WithLp.toLp 2 (fun direction => derivative direction point) = (0 : SpatialPoint) := by
        ext direction
        simp only [PiLp.toLp_apply, PiLp.zero_apply]
        exact (hgradient direction).trans (indicator_of_notMem hnotOuter _)
      rw [hflux, indicator_of_notMem hmember, hgradientZero]
      exact congrArg (fun vector : SpatialPoint => vector index)
        (metricViscousProfileFlux_zero scale hscale _ _ _ viscosity point).symm
  have hreflectedComponents (index : SpatialIndex) :
      signedExtension normal (-reflectionSign normal index) (extendL2 hupper (components index))
        =ᵐ[volume.restrict whole] fun point => reflectedFlux point
          (vectorOfClasses (fun direction => extension direction.succ) point) index := by
    have hflux := signedExtension_congr_ae_on_face_ball normal base hbase radius
      (-reflectionSign normal index) (hzeroExtendedFlux index)
    filter_upwards [hflux, ae_restrict_of_ae (ae_all_iff.mpr (fun direction =>
      oddGradient_zeroExtension_signed_ae houter normal (fun _ hp => hp.2) graph direction)),
      ae_all_iff.mpr hderivative, vectorOfClasses_ae (fun direction => extension direction.succ)]
      with point hfluxPoint hoddPoint hderivativePoint hvectorPoint
    rw [hfluxPoint, hvectorPoint]
    have hvector : WithLp.toLp 2 (fun direction => extension direction.succ point) =
        WithLp.toLp 2 (fun direction => signedExtension normal (-reflectionSign normal direction)
          (derivative direction) point) := by
      congr 1
      funext direction
      exact (hderivativePoint direction).trans (hoddPoint direction)
    rw [hvector]
    exact (dirichletReflectedProfileFlux_odd_gradient normal scale hscale matrix density prescribed viscosity
      hpositive derivative point index).symm
  let reflectedForcing := signedExtension normal (-1) (extendL2 hupper forcing)
  have hreflectedForcingLp : MemLp reflectedForcing 2 (volume.restrict whole) :=
    ((oddScalar_memLp normal (Lp.memLp (extendL2 hupper forcing))).ae_eq
      (oddScalar_zeroExtension_signed_ae hupper normal (fun _ hp => hp.2) forcing)).mono_measure
        Measure.restrict_le_self
  have hforcingZeroBound : ∀ᵐ point ∂volume, |extendL2 hupper forcing point| ≤ sourceBound := by
    have hlocal := (ae_restrict_iff' hupper).mp hforcing
    filter_upwards [coeFn_extendL2 hupper forcing, hlocal] with point hextended hbound
    by_cases hmember : point ∈ upper
    · rw [hextended, indicator_of_mem hmember]
      exact hbound hmember
    · rw [hextended, indicator_of_notMem hmember, abs_zero]
      exact hsourceBound
  have hforcingReflectedBound : ∀ᵐ point ∂volume, |reflectedForcing point| ≤ sourceBound := by
    filter_upwards [hforcingZeroBound,
      (reflection normal).measurePreserving.quasiMeasurePreserving.ae hforcingZeroBound]
      with point hpoint hreflected
    by_cases hnormal : 0 ≤ point normal
    · simpa only [reflectedForcing, signedExtension_of_nonneg normal (-1) _ hnormal] using hpoint
    · simpa only [reflectedForcing, signedExtension_of_neg normal (-1) _ (lt_of_not_ge hnormal),
        neg_one_mul, abs_neg] using hreflected
  refine ⟨extension, hreflectedForcingLp.toLp reflectedForcing, hextension, hvalue, hderivative, ?_,
    hreflectedForcingLp.coeFn_toLp, ?_⟩
  · filter_upwards [hreflectedForcingLp.coeFn_toLp, ae_restrict_of_ae hforcingReflectedBound]
      with point hequal hbound
    rwa [hequal]
  · intro test htest
    have hweak := odd_flux_identity_of_local_L2_tests_at_face_center normal base hbase radius
      components forcing htests test htest
    have hleft (index : SpatialIndex) :
        (∫ point, signedExtension normal (-reflectionSign normal index) (extendL2 hupper (components index)) point *
          partialD index test point) =
        ∫ point in whole, reflectedFlux point (vectorOfClasses (fun direction => extension direction.succ) point) index *
          partialD index test point := by
      calc
        _ = ∫ point in whole,
            signedExtension normal (-reflectionSign normal index) (extendL2 hupper (components index)) point *
              partialD index test point := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro point hpoint
          have hnot : point ∉ tsupport test := fun hmem => hpoint (htest.2.2 hmem)
          unfold partialD
          rw [fderiv_of_notMem_tsupport ℝ hnot]
          simp
        _ = _ := integral_congr_ae ((hreflectedComponents index).mono fun point hpoint =>
          congrArg (fun value : ℝ => value * partialD index test point) hpoint)
    have hright : (∫ point, reflectedForcing point * test point) =
        ∫ point in whole, (hreflectedForcingLp.toLp reflectedForcing) point * test point := by
      calc
        _ = ∫ point in whole, reflectedForcing point * test point := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro point hpoint
          rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (htest.2.2 hmem)), mul_zero]
        _ = _ := integral_congr_ae (hreflectedForcingLp.coeFn_toLp.symm.mono fun point hpoint =>
          congrArg (fun value : ℝ => value * test point) hpoint)
    have hwholeFlux : MemLp
        (fun point => reflectedFlux point (vectorOfClasses (fun direction => extension direction.succ) point))
        2 (volume.restrict whole) := by
      apply (Lp.memLp (vectorOfClasses (fun direction => extension direction.succ))).of_le_mul
        (c := vectorLip)
        ((hcontinuous.measurable.comp (measurable_id.prodMk
          (Lp.stronglyMeasurable (vectorOfClasses (fun direction => extension direction.succ))).measurable)).aestronglyMeasurable)
      exact Eventually.of_forall fun point => hgrowth point _
    have hterm (index : SpatialIndex) : IntegrableOn
        (fun point => reflectedFlux point (vectorOfClasses (fun direction => extension direction.succ) point) index *
          partialD index test point) whole volume :=
      (memLp_piLp_iff.mp hwholeFlux index).integrable_mul (htest.memLp_partialD index)
    calc
      _ = ∫ point in whole, ∑ index : SpatialIndex,
          reflectedFlux point (vectorOfClasses (fun direction => extension direction.succ) point) index *
            partialD index test point := by
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by
          simp only [reflectedFlux, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
            partialD, partialDerivative, spatialDirection]
      _ = ∑ index, ∫ point in whole,
          reflectedFlux point (vectorOfClasses (fun direction => extension direction.succ) point) index *
            partialD index test point := integral_finsetSum _ (fun index _ => hterm index)
      _ = ∑ index, ∫ point,
          signedExtension normal (-reflectionSign normal index) (extendL2 hupper (components index)) point *
            partialD index test point := Finset.sum_congr rfl (fun index _ => (hleft index).symm)
      _ = ∫ point, reflectedForcing point * test point := hweak
      _ = _ := hright

theorem exists_odd_profile_weak_extension
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale) (matrix : SpatialPoint → CovariantTensor)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (vectorLip : ℝ) (hvectorLip : 0 ≤ vectorLip)
    (hcontinuous : Continuous (Function.uncurry
      (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity)))
    (hlipschitz : ∀ point first second,
      ‖dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point first -
        dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point second‖ ≤
          vectorLip * ‖first - second‖)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (metricViscousProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed viscosity point
              (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
            ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    let outer := ball base outerRadius ∩ upperHalfSpace normal
    let houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    ∃ extension : H1amb (ball base radius), ∃ extendedForcing : L2D (ball base radius),
      extension ∈ W12 (ball base radius) ∧
      ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        oddScalar normal (extendL2 houter (graph 0))) ∧
      (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)]
          oddGradient normal (fun index => extendL2 houter (graph index.succ)) direction) ∧
      (∀ᵐ point ∂volume.restrict (ball base radius), |extendedForcing point| ≤ sourceBound) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius,
          inner ℝ (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point
            (vectorOfClasses (fun index => extension index.succ) point)) (gradient test point)) =
              ∫ point in ball base radius, extendedForcing point * test point := by
  obtain ⟨extension, extendedForcing, hmem, hvalue, hderivative, hbound, _hforcing, hweak⟩ :=
    exists_odd_profile_weak_extension_with_forcing normal base hbase outerRadius radius hradii
      scale hscale matrix density prescribed viscosity hpositive vectorLip hvectorLip
      hcontinuous hlipschitz graph hgraph forcing sourceBound hsourceBound hforcing hequation
  exact ⟨extension, extendedForcing, hmem, hvalue, hderivative, hbound, hweak⟩

end

end JSPPenrose.CoupledWarp
