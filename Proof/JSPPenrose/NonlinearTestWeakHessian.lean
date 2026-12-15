module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.NonlinearFluxH2
public import JSPPenrose.CoordinateWeakHessian
public import JSPPenrose.ArtificialDirichletWeakReflection
public import JSPPenrose.IntrinsicH1CoordinatePartials

/-! The original nonlinear test equation supplies genuine weak Hessians for its C1 representative. -/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology NNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_weak_hessian_of_nonlinear_test_equation
    (center : SpatialPoint) (radius innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius)
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (hflux : Measurable (Function.uncurry flux))
    (ellipticity vectorLip spatialLip : ℝ) (hellipticity : 0 < ellipticity)
    (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hzero : ∀ point ∈ closedBall center radius, flux point 0 = 0)
    (hmonotone : ∀ point ∈ closedBall center radius, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (hlipschitz : ∀ point ∈ closedBall center radius, ∀ first second,
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖)
    (hspatial : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius))
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius,
        inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball center innerRadius),
      ∀ row, HasWeakGradOn (ball center innerRadius) (graph row.succ)
        (fun direction => hessian row direction) := by
  let region := ball center radius
  have hfluxLp (current : H1amb region) : MemLp
      (fun point => flux point (vectorOfClasses (fun index => current index.succ) point))
      2 (volume.restrict region) := by
    apply (Lp.memLp (vectorOfClasses (fun index => current index.succ))).of_le_mul
      (c := vectorLip) ((hflux.comp (measurable_id.prodMk
        (Lp.stronglyMeasurable (vectorOfClasses (fun index => current index.succ))).measurable)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    simpa only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, hzero point (ball_subset_closedBall hpoint), sub_zero] using
      hlipschitz point (ball_subset_closedBall hpoint) (vectorOfClasses (fun index => current index.succ) point) 0
  let components := fun index => ((hfluxLp graph).eval_piLp index).toLp
    (fun point => flux point (vectorOfClasses (fun index => graph index.succ) point) index)
  have hcomponents (index : SpatialIndex) : components index =ᵐ[volume.restrict region]
      fun point => flux point (vectorOfClasses (fun index => graph index.succ) point) index :=
    ((hfluxLp graph).eval_piLp index).coeFn_toLp
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∑ index, ∫ point in region, components index point * partialD index test point) =
        ∫ point in region, forcing point * test point := by
    calc
      _ = ∫ point in region, ∑ index : SpatialIndex, components index point * partialD index test point :=
        (integral_finsetSum _ (fun index _ =>
          (Lp.memLp (components index)).integrable_mul (htest.memLp_partialD index))).symm
      _ = ∫ point in region, inner ℝ
          (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := hequation test htest
  have hcompleted (test : H01 region) :
      (∫ point in region, inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point))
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
  apply exists_weak_hessian_on_inner_ball center radius innerRadius hinner hradii graph
  intro compact hcompact hinside
  exact exists_second_weak_derivatives_of_nonlinear_flux center radius flux
    ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip
    hzero hmonotone hlipschitz hspatial (fun current => (hfluxLp current).aestronglyMeasurable)
    graph hgraph forcing hcompleted hcompact hinside

theorem exists_C1_representative_weak_hessian_of_nonlinear_test_equation
    (center : SpatialPoint) (radius innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius)
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (hflux : Measurable (Function.uncurry flux))
    (ellipticity vectorLip spatialLip : ℝ) (hellipticity : 0 < ellipticity)
    (hvectorLip : 0 ≤ vectorLip) (hspatialLip : 0 ≤ spatialLip)
    (hzero : ∀ point ∈ closedBall center radius, flux point 0 = 0)
    (hmonotone : ∀ point ∈ closedBall center radius, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (hlipschitz : ∀ point ∈ closedBall center radius, ∀ first second,
      ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖)
    (hspatial : ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius))
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius,
        inner ℝ (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point)
    (representative : SpatialPoint → ℝ)
    (hregular : ContDiffOn ℝ 1 representative (ball center radius))
    (hvalue : representative =ᵐ[volume.restrict (ball center radius)] graph 0) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball center innerRadius),
      (∀ direction, MemLp (partialD direction representative) 2 (volume.restrict (ball center innerRadius))) ∧
      ∀ direction, HasWeakGradOn (ball center innerRadius) (partialD direction representative)
        (fun index => hessian direction index) := by
  obtain ⟨hessian, hweak⟩ := exists_weak_hessian_of_nonlinear_test_equation center radius innerRadius
    hinner hradii flux hflux ellipticity vectorLip spatialLip hellipticity hvectorLip hspatialLip
    hzero hmonotone hlipschitz hspatial graph hgraph forcing hequation
  have hsubset : ball center innerRadius ⊆ ball center radius := ball_subset_ball hradii.le
  have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball graph hgraph
    representative hregular hvalue.symm
  have hpartialLocal (direction : SpatialIndex) : graph direction.succ
      =ᵐ[volume.restrict (ball center innerRadius)] partialD direction representative :=
    ae_restrict_of_ae_restrict_of_subset hsubset (hpartials direction)
  refine ⟨hessian, ?_, ?_⟩
  · intro direction
    exact ((Lp.memLp (graph direction.succ)).mono_measure
      (Measure.restrict_mono hsubset le_rfl)).ae_eq (hpartialLocal direction)
  · intro direction
    exact (hweak direction).congr_ae (hpartialLocal direction) (fun _ => EventuallyEq.rfl)

end

end JSPPenrose.NonlinearEvans
