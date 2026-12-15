module

public import JSPPenrose.SignedSourceMeasure
public import JSPPenrose.HarmonicCorrectionGradientHolder
public import JSPPenrose.NaturalGrowthHolderRepresentative

/-! An integrable scalar Morrey datum with exponent greater than two gives a Holder gradient. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section
set_option maxHeartbeats 1600000

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

theorem exists_uniform_poisson_morrey_gradient_holder
    (center : SpatialPoint) (radius commonRadius massCoefficient beta gradientBound : ℝ)
    (hradius : 0 < radius) (hunit : radius ≤ 1) (hsmall : 4 * radius ≤ commonRadius)
    (hmassCoefficient : 0 ≤ massCoefficient) (hbeta : 1 < beta)
    (hgradientBound : 0 ≤ gradientBound) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ∃ exponent > (0 : ℝ), ∃ bound ≥ (0 : ℝ),
      ∀ (graph : H1amb (ball center (2 * radius)))
        (source function : SpatialPoint → ℝ),
        graph ∈ W12 (ball center (2 * radius)) →
        Measurable source → IntegrableOn source (ball center (2 * radius)) →
        ContinuousOn function (ball center (2 * radius)) →
        ((graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center (2 * radius))] function) →
        ‖vectorOfClasses (fun row => graph row.succ)‖ ≤ gradientBound →
        (∀ test : SpatialPoint → ℝ, IsTestFn (ball center (2 * radius)) test →
          (∫ point in ball center (2 * radius), inner ℝ
            (vectorOfClasses (fun row => graph row.succ) point) (gradient test point)) =
              ∫ point in ball center (2 * radius), source point * test point) →
        (∀ point ∈ ball center (2 * radius), ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          (volume.withDensity (fun other => ENNReal.ofReal |source other|)) (closedBall point size) ≤
            ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        ContDiffOn ℝ 1 function (ball center innerRadius) ∧
          HolderOnWith (Real.toNNReal bound) (Real.toNNReal exponent)
            (gradient function) (ball center innerRadius) := by
  have hcommon : 0 < commonRadius := lt_of_lt_of_le (by positivity : 0 < 4 * radius) hsmall
  obtain ⟨correctionConstant, hcorrectionConstant, hcorrector⟩ :=
    exists_uniform_scalar_morrey_correction commonRadius massCoefficient beta
      hcommon hmassCoefficient (by linarith)
  obtain ⟨innerRadius, hinnerRadius, hinnerSmall, exponent, hexponent, bound, hbound, hholder⟩ :=
    exists_uniform_gradient_holder_of_harmonic_corrections center radius (beta - 1)
      (correctionConstant * massCoefficient) gradientBound hradius (by linarith)
      (mul_nonneg hcorrectionConstant.le hmassCoefficient) hgradientBound
  refine ⟨innerRadius, hinnerRadius, hinnerSmall, exponent, hexponent, bound, hbound, ?_⟩
  intro graph source function hgraph hsource hintegrable hfunction hvalue hgradient hequation hmorrey
  apply hholder graph hgraph hgradient ?_ function hfunction hvalue
  intro point hpoint size hsize hsizeSmall
  have hinside : ball point size ⊆ ball center (2 * radius) := by
    apply ball_subset_ball'
    have hdist : dist point center < radius := hpoint
    linarith
  obtain ⟨correction, hcorrection, henergy⟩ := hcorrector point size hsize
    (hsizeSmall.trans hunit) (by linarith) source hsource (hintegrable.mono_set hinside)
    (fun other ho scale hs hscale => hmorrey other (hinside ho) scale hs hscale)
  let restricted := localGraphRestriction isOpen_ball.measurableSet (ball point size) graph
  have hrestricted : restricted ∈ W12 (ball point size) :=
    localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet hinside graph hgraph
  have hcomponent (row : SpatialIndex) : (restricted row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball point size)] graph row.succ :=
    localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hinside graph row.succ
  have hgradientLocal : vectorOfClasses (fun row => restricted row.succ)
      =ᵐ[volume.restrict (ball point size)] vectorOfClasses (fun row => graph row.succ) := by
    filter_upwards [vectorOfClasses_ae (fun row => restricted row.succ),
      ae_restrict_of_ae_restrict_of_subset hinside (vectorOfClasses_ae (fun row => graph row.succ)),
      ae_all_iff.mpr hcomponent] with other hfirst hsecond hequal
    rw [hfirst, hsecond]
    ext row
    exact hequal row
  have hlocalEquation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball point size) test →
      (∫ other in ball point size, inner ℝ
        (vectorOfClasses (fun row => restricted row.succ) other) (gradient test other)) =
          ∫ other in ball point size, source other * test other := by
    intro test htest
    have hrestriction := weak_flux_equation_restrict hinside
      (fun other => vectorOfClasses (fun row => graph row.succ) other) source
      (fun test => hequation test test.property)
    have hsmallEquation := hrestriction ⟨test, htest⟩
    apply (integral_congr_ae ?_).trans hsmallEquation
    filter_upwards [hgradientLocal] with other ho
    rw [ho]
  have hhomogeneousTests : ∀ test : SpatialPoint → ℝ, IsTestFn (ball point size) test →
      (∫ other in ball point size, inner ℝ
        (vectorOfClasses (fun row => (restricted - (correction : H1amb (ball point size))) row.succ) other)
        (gradient test other)) = 0 := by
    intro test htest
    have hvector : vectorOfClasses
        (fun row => (restricted - (correction : H1amb (ball point size))) row.succ) =
        vectorOfClasses (fun row => restricted row.succ) -
          vectorOfClasses (fun row => (correction : H1amb (ball point size)) row.succ) := by
      apply Lp.ext
      filter_upwards [vectorOfClasses_ae
          (fun row => (restricted - (correction : H1amb (ball point size))) row.succ),
        vectorOfClasses_ae (fun row => restricted row.succ),
        vectorOfClasses_ae (fun row => (correction : H1amb (ball point size)) row.succ),
        Lp.coeFn_sub (vectorOfClasses (fun row => restricted row.succ))
          (vectorOfClasses (fun row => (correction : H1amb (ball point size)) row.succ)),
        ae_all_iff.mpr (fun row : SpatialIndex => Lp.coeFn_sub (restricted row.succ)
          ((correction : H1amb (ball point size)) row.succ))] with other hm hr hc hd he
      rw [hm, hd, Pi.sub_apply, hr, hc]
      ext row
      exact he row
    have htestMem : MemLp (gradient test) 2 (volume.restrict (ball point size)) := by
      apply (Lp.memLp (vectorOfClasses (fun index => htest.testGraph index.succ))).ae_eq
      filter_upwards [vectorOfClasses_ae (fun index => htest.testGraph index.succ),
        ae_all_iff.mpr (fun index => htest.coeFn_partialCls index)] with point hvector hcomponents
      rw [hvector]
      ext index
      change htest.testGraph index.succ point = _
      rw [IsTestFn.testGraph_succ, hcomponents index]
      simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
        (EllipticPdes.inner_gradient_right test point (EuclideanSpace.single index 1)).symm
    let testGradient := htestMem.toLp (gradient test)
    have hfirstIntegrable : Integrable (fun other => inner ℝ
        (vectorOfClasses (fun row => restricted row.succ) other) (gradient test other))
        (volume.restrict (ball point size)) := by
      apply (L2.integrable_inner (𝕜 := ℝ) (vectorOfClasses (fun row => restricted row.succ))
        testGradient).congr
      filter_upwards [htestMem.coeFn_toLp] with other ho
      rw [ho]
    have hsecondIntegrable : Integrable (fun other => inner ℝ
        (vectorOfClasses (fun row => (correction : H1amb (ball point size)) row.succ) other)
        (gradient test other)) (volume.restrict (ball point size)) := by
      apply (L2.integrable_inner (𝕜 := ℝ)
        (vectorOfClasses (fun row => (correction : H1amb (ball point size)) row.succ))
        testGradient).congr
      filter_upwards [htestMem.coeFn_toLp] with other ho
      rw [ho]
    calc
      _ = (∫ other in ball point size, inner ℝ
          (vectorOfClasses (fun row => restricted row.succ) other) (gradient test other)) -
          ∫ other in ball point size, inner ℝ
            (vectorOfClasses (fun row => (correction : H1amb (ball point size)) row.succ) other)
            (gradient test other) := by
        rw [← integral_sub hfirstIntegrable hsecondIntegrable]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (vectorOfClasses (fun row => restricted row.succ))
          (vectorOfClasses (fun row => (correction : H1amb (ball point size)) row.succ))] with other ho
        rw [hvector, ho, Pi.sub_apply, inner_sub_left]
      _ = 0 := by rw [hlocalEquation test htest, hcorrection test htest, sub_self]
  refine ⟨correction, (W12 (ball point size)).sub_mem hrestricted
    (H01_le_W12 (ball point size) correction.property),
    homogeneous_laplace_on_h01_of_tests _ _ hhomogeneousTests, ?_⟩
  have hpower : 1 + 2 * beta = 3 + 2 * (beta - 1) := by ring
  simpa only [hpower] using henergy

end

end JSPPenrose.CompactFlatHessian
