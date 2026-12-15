module

public import JSPPenrose.TranslatedGradientHolder
public import JSPPenrose.CoordinateJangGradientSix
public import JSPPenrose.ContinuousGradientC1
public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.MetricProfileLocalization

/-! Local structural bounds suffice for the actual nonlinear weak C¹ representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Classical ContDiff RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem exists_C1_representative_of_H2_local_flux
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (hflux : Measurable (Function.uncurry flux))
    (hzero : ∀ point ∈ closedBall center radius, flux point 0 = 0)
    (ellipticity vectorLip spatialLip : ℝ) (hellipticity : 0 < ellipticity)
    (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hmonotone : ∀ point ∈ closedBall center radius, ∀ first second, ellipticity * ‖first - second‖ ^ 2 ≤
      inner ℝ (flux point first - flux point second) (first - second))
    (hlipschitz : ∀ point ∈ closedBall center radius, ∀ first second,
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖)
    (hspatial : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball center radius))
    (hgraph : graph ∈ W12 (ball center radius))
    (hsecond : ∀ compact : Set SpatialPoint, IsCompact compact → compact ⊆ ball center radius →
      ∀ direction index : SpatialIndex, ∃ derivative : L2D compact,
        HasWeakDerivOn compact direction
          (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative)
    (forcing : L2D (ball center radius))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball center radius), |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius,
        inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 8))] graph 0) ∧
      (∀ direction, (fun point => partialD direction representative point)
        =ᵐ[volume.restrict (ball center (radius / 8))] graph direction.succ) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 8), ∀ y ∈ ball center (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  let domain := ball center radius
  let controlled := closedBall center (3 * radius / 4)
  let working := ball center (radius / 2)
  let innerRegion := ball center (radius / 8)
  let vector := vectorOfClasses (fun index => graph index.succ)
  have hcontrolledDomain : controlled ⊆ domain := closedBall_subset_ball (by linarith)
  have hworkingControlled : working ⊆ controlled :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hworkingDomain : working ⊆ domain := ball_subset_ball (by linarith)
  have hinnerWorking : innerRegion ⊆ working := ball_subset_ball (by linarith)
  have hinnerDomain : innerRegion ⊆ domain := hinnerWorking.trans hworkingDomain
  have hcontrolledOuter : controlled ⊆ closedBall center radius :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨cutoff, hcutoff, hone, _⟩ := exists_isTestFn_one_nhdsSet_of_isCompact
    (isCompact_closedBall center (3 * radius / 4)) isOpen_ball hcontrolledDomain
  obtain ⟨margin, hmargin, hmarginProperty⟩ := exists_margin_of_isCompact_subset_isOpen
    (isCompact_closedBall center (radius / 2)) isOpen_ball
    (closedBall_subset_ball (by linarith : radius / 2 < 3 * radius / 4))
  have hshiftControlled : ∀ direction step, |step| < margin → ∀ point ∈ working,
      point + hshift direction step ∈ controlled := by
    intro direction step hstep point hpoint
    exact ball_subset_closedBall (hmarginProperty direction step hstep point (ball_subset_closedBall hpoint))
  have hfluxMeasurable : AEStronglyMeasurable (fun point => flux point (vector point))
      (volume.restrict domain) :=
    (hflux.comp (measurable_id.prodMk (Lp.stronglyMeasurable vector).measurable)).aestronglyMeasurable
  have hfluxLp : MemLp (fun point => flux point (vector point)) 2 (volume.restrict domain) := by
    apply (Lp.memLp vector).of_le_mul (c := vectorLip) hfluxMeasurable
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    have hclosed := ball_subset_closedBall hpoint
    simpa only [hzero point hclosed, sub_zero] using hlipschitz point hclosed (vector point) 0
  let originalFlux := hfluxLp.toLp (fun point => flux point (vector point))
  have horiginalFlux : originalFlux =ᵐ[volume.restrict domain] fun point => flux point (vector point) :=
    hfluxLp.coeFn_toLp
  obtain ⟨source, hsource, hsourcePointwise, hsourceAE⟩ := bounded_source_representative
    (Lp.stronglyMeasurable forcing).measurable hsourceBound hforcing
  have hweak (test : SpatialPoint → ℝ) (htest : IsTestFn domain test) :
      (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in domain, source point * test point := by
    calc
      _ = ∫ point in domain, inner ℝ (flux point (vector point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [horiginalFlux] with point hpoint
        rw [hpoint]
      _ = ∫ point in domain, forcing point * test point := hequation test htest
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsourceAE] with point hpoint
        rw [hpoint]
  have hgradientSix := gradient_memLp_six_of_local_second_derivatives
    center radius (radius / 2) (by linarith) (by linarith) graph hsecond
  let bound := max vectorLip ellipticity
  have hshiftSpatial : ∀ direction step, |step| < margin → ∀ point ∈ working,
      ‖flux (point + hshift direction step) (vector point) - flux point (vector point)‖ ≤
        spatialLip * |step| * ‖vector point‖ := by
    intro direction step hstep point hpoint
    simpa only [add_sub_cancel_left, hshift, norm_smul, Real.norm_eq_abs,
      EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using
        hspatial (point + hshift direction step)
          (hcontrolledOuter (hshiftControlled direction step hstep point hpoint))
          point (ball_subset_closedBall (hworkingDomain hpoint)) (vector point)
  have hholder := gradient_holder_of_measurable_flux_bounds isOpen_ball
    center (radius / 2) (by linarith) hworkingDomain hworkingControlled
    graph hgraph hcutoff hone flux hflux originalFlux horiginalFlux source hsource
    sourceBound hsourceBound hsourcePointwise hweak ellipticity bound spatialLip
    hellipticity (hvectorLip.trans (le_max_left _ _)) (le_max_right _ _) hspatialLip
    margin hmargin
    (fun direction step hstep point hpoint => hcontrolledDomain (hshiftControlled direction step hstep point hpoint))
    hshiftControlled
    (fun direction step hstep point hpoint => hmonotone (point + hshift direction step)
      (hcontrolledOuter (hshiftControlled direction step hstep point hpoint)))
    (fun direction step hstep point hpoint first second =>
      (hlipschitz (point + hshift direction step)
        (hcontrolledOuter (hshiftControlled direction step hstep point hpoint)) first second).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    hshiftSpatial hgradientSix
  have hholderInner : ∀ direction : SpatialIndex, ∃ first : SpatialPoint → ℝ,
      ContinuousOn first innerRegion ∧ (first =ᵐ[volume.restrict innerRegion] graph direction.succ) ∧
      ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ innerRegion, ∀ y ∈ innerRegion, |first y - first x| ≤ constant * dist y x ^ exponent := by
    simpa only [div_div, show (2 : ℝ) * 4 = 8 by norm_num] using hholder
  choose first hfirst hfirstAE exponent hexponent constant hconstant hfirstHolder using hholderInner
  let localGraph := localGraphRestriction isOpen_ball.measurableSet innerRegion graph
  have hlocalGraph := localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
    hinnerDomain graph hgraph
  have hcomponents := localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hinnerDomain graph
  have hfirstLocalAE (direction : SpatialIndex) : first direction =ᵐ[volume.restrict innerRegion] localGraph direction.succ :=
    Filter.EventuallyEq.trans (hfirstAE direction) (hcomponents direction.succ).symm
  have hcomponentSix (direction : SpatialIndex) : MemLp (localGraph direction.succ) 6
      (volume.restrict innerRegion) := by
    have hraw := (hgradientSix.eval_piLp direction).mono_measure (Measure.restrict_mono hinnerWorking le_rfl)
    have hvectorAE := ae_restrict_of_ae_restrict_of_subset hinnerDomain (vectorOfClasses_ae (fun index => graph index.succ))
    have hequal : (fun point => vector point direction) =ᵐ[volume.restrict innerRegion] localGraph direction.succ := by
      filter_upwards [hvectorAE, hcomponents direction.succ] with point hvector hcomponent
      have hentry : vector point direction = graph direction.succ point := by
        simpa only [PiLp.toLp_apply] using congrArg (fun value : SpatialPoint => value direction) hvector
      exact hentry.trans hcomponent.symm
    exact hraw.ae_eq hequal
  obtain ⟨representative, hC1, hvalueAE, hderivative⟩ :=
    exists_C1_representative_of_continuous_weak_gradient center (by linarith : 0 < radius / 8)
      localGraph hlocalGraph first hfirst hfirstLocalAE hcomponentSix
  have hpartial (direction : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ innerRegion) :
      partialD direction representative point = first direction point := by
    change fderiv ℝ representative point (EuclideanSpace.single direction 1) = _
    rw [(hderivative point hpoint).fderiv, gradCLM_apply_single]
  refine ⟨representative, hC1, Filter.EventuallyEq.trans hvalueAE (hcomponents 0), ?_, ?_⟩
  · intro direction
    have hclassicalAE : (fun point => partialD direction representative point)
        =ᵐ[volume.restrict innerRegion] first direction :=
      (ae_restrict_mem isOpen_ball.measurableSet).mono fun point hpoint => hpartial direction point hpoint
    exact Filter.EventuallyEq.trans hclassicalAE (hfirstAE direction)
  · intro direction
    refine ⟨exponent direction, hexponent direction, constant direction, hconstant direction, ?_⟩
    intro x hx y hy
    rw [hpartial direction y hy, hpartial direction x hx]
    exact hfirstHolder direction x hx y hy

theorem exists_C1_representative_of_local_nonlinear_weak_equation
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (hflux : Measurable (Function.uncurry flux))
    (hzero : ∀ point ∈ closedBall center radius, flux point 0 = 0)
    (ellipticity vectorLip spatialLip : ℝ) (hellipticity : 0 < ellipticity)
    (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hmonotone : ∀ point ∈ closedBall center radius, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (hlipschitz : ∀ point ∈ closedBall center radius, ∀ first second,
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖)
    (hspatial : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius)) (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball center radius), |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius,
        inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 8))] graph 0) ∧
      (∀ direction, (fun point => partialD direction representative point)
        =ᵐ[volume.restrict (ball center (radius / 8))] graph direction.succ) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 8), ∀ y ∈ ball center (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  let region := ball center radius
  have hfluxLp : MemLp
      (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point))
      2 (volume.restrict region) := by
    have hmeasurable : AEStronglyMeasurable
        (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point))
        (volume.restrict region) := (hflux.comp (measurable_id.prodMk
      (Lp.stronglyMeasurable (vectorOfClasses (fun index => graph index.succ))).measurable)).aestronglyMeasurable
    apply (Lp.memLp (vectorOfClasses (fun index => graph index.succ))).of_le_mul
      (c := vectorLip) hmeasurable
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    have hclosed := ball_subset_closedBall hpoint
    simpa only [hzero point hclosed, sub_zero] using
      hlipschitz point hclosed (vectorOfClasses (fun index => graph index.succ) point) 0
  let components := fun index => (hfluxLp.eval_piLp index).toLp
    (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point) index)
  have hcomponents (index : SpatialIndex) : components index =ᵐ[volume.restrict region]
      fun point => flux point (vectorOfClasses (fun index => graph index.succ) point) index :=
    (hfluxLp.eval_piLp index).coeFn_toLp
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∑ index, ∫ point in region, components index point * partialD index test point) =
        ∫ point in region, forcing point * test point := by
    have hterm (index : SpatialIndex) : IntegrableOn
        (fun point => components index point * partialD index test point) region volume :=
      (Lp.memLp (components index)).integrable_mul (htest.memLp_partialD index)
    calc
      _ = ∫ point in region, ∑ index : SpatialIndex, components index point * partialD index test point :=
        (integral_finsetSum _ (fun index _ => hterm index)).symm
      _ = ∫ point in region, inner ℝ
          (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := hequation test htest
  have hcompleted (test : H01 region) :
      (∫ point in region, inner ℝ
        (flux point (vectorOfClasses (fun index => graph index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb region) index.succ) point)) =
      inner ℝ forcing ((test : H1amb region) 0) := by
    have h := JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet.flux_identity_on_H01_of_tests
      components forcing htests test.property
    rw [← vectorOfClasses_inner, L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [vectorOfClasses_ae components, ae_all_iff.mpr hcomponents] with point hvector hentries
    rw [hvector]
    congr 1
    ext index
    exact (hentries index).symm
  have hsecond : ∀ compact : Set SpatialPoint, IsCompact compact → compact ⊆ ball center radius →
      ∀ direction index : SpatialIndex, ∃ derivative : L2D compact,
        HasWeakDerivOn compact direction
          (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative := by
    intro compact hcompact hinside
    exact exists_second_weak_derivatives_of_nonlinear_flux center radius flux
      ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip
      hzero hmonotone hlipschitz hspatial
      (fun current => (hflux.comp (measurable_id.prodMk
        (Lp.stronglyMeasurable (vectorOfClasses (fun index => current index.succ))).measurable)).aestronglyMeasurable)
      graph hgraph forcing hcompleted hcompact hinside
  exact exists_C1_representative_of_H2_local_flux center radius hradius flux hflux hzero
    ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip
    hmonotone hlipschitz hspatial graph hgraph hsecond forcing sourceBound hsourceBound hforcing hequation

end

end JSPPenrose.NonlinearEvans

