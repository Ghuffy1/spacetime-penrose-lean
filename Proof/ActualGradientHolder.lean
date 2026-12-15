module

public import PoissonPorts.PoissonGradientHolder
public import ActualLaplacianMorrey

/-! Bounded inhomogeneous fixed-axis data control the same full gradient on a common interior ball. -/

@[expose] public section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal RealInnerProductSpace ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans CompactFlatHessian

theorem exists_uniform_inhomogeneous_fixed_axis_gradient_holder
    (center : SpatialPoint) (radius lower axialBound gradientBound sourceBound : ℝ)
    (hradius : 0 < radius) (hlower : 0 < lower)
    (haxialBound : 0 ≤ axialBound) (hgradientBound : 0 ≤ gradientBound) (hsourceBound : 0 ≤ sourceBound) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
      ∀ (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
      (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ),
      ContinuousOn function (ball center radius) →
      EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        function (EllipticPdes.Embedding.gradCLM first) volume →
      (∀ row, EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        (first row) (second row) volume) →
      ∀ hfirstLp : (∀ row, MemLp (first row) 2 (volume.restrict (ball center radius))),
      (∀ row column, MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict (ball center radius))) →
      ∀ (graph : H1amb (ball center radius)), graph ∈ W12 (ball center radius) →
      ((graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] function) →
      (∀ row, (graph row.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball center radius)] first row) →
      ‖vectorOfClasses (fun row => graph row.succ)‖ ≤ gradientBound →
      ∀ (axis : SpatialIndex) (coefficient scalarSource : SpatialPoint → ℝ),
      AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        lower ≤ coefficient point ∧ coefficient point ≤ 1) →
      AEStronglyMeasurable scalarSource (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius), |scalarSource point| ≤ sourceBound) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        (∑ row, second row point (EuclideanSpace.single row 1)) +
          (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = scalarSource point) →
      ‖(hfirstLp axis).toLp (first axis)‖ ≤ axialBound →
      ContDiffOn ℝ 1 function (ball center innerRadius) ∧
        HolderOnWith (Real.toNNReal constant) (Real.toNNReal exponent)
          (gradient function) (ball center innerRadius) := by
  obtain ⟨morreyExponent, hmorreyExponent, hmorreyExponentOne, morreyConstant, hmorreyConstant, hmorrey⟩ :=
    exists_uniform_fixed_axis_laplacian_morrey center radius lower axialBound sourceBound
      hradius hlower haxialBound hsourceBound
  let localRadius := min (radius / 16) 1
  let poissonConstant := morreyConstant
  have hlocalPositive : 0 < localRadius := by dsimp only [localRadius]; positivity
  have hlocalOriginal : localRadius ≤ radius / 16 := min_le_left _ _
  have hlocalOne : localRadius ≤ 1 := min_le_right _ _
  obtain ⟨innerRadius, hinnerRadius, hinnerSmall, exponent, hexponent, constant, hconstant, hholder⟩ :=
    exists_uniform_poisson_gradient_holder center localRadius morreyExponent poissonConstant
      gradientBound hlocalPositive hmorreyExponent (by dsimp only [poissonConstant]; positivity) hgradientBound
  refine ⟨innerRadius, hinnerRadius, hinnerSmall.trans ?_, exponent, hexponent, constant, hconstant, ?_⟩
  · exact hlocalOriginal.trans_lt (by linarith)
  intro function first second hcontinuous hfirst hsecond hfirstLp hsecondLp graph hgraph hvalue
    hgradient hgradientNorm axis coefficient scalarSource hcoefficient hrange hsourceMeasurable hsourceBounded hequation haxisNorm
  let region := ball center (2 * localRadius)
  have hregion : region ⊆ ball center radius := by
    apply ball_subset_ball
    linarith
  let restricted := localGraphRestriction isOpen_ball.measurableSet region graph
  have hrestricted : restricted ∈ W12 region :=
    localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet hregion graph hgraph
  have hcomponents (component : Fin 4) : (restricted component : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] (graph component : SpatialPoint → ℝ) :=
    localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hregion graph component
  have hrestrictedGradient (row : SpatialIndex) : (restricted row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] first row :=
    (hcomponents row.succ).trans (ae_restrict_of_ae_restrict_of_subset hregion (hgradient row))
  let sourceValue : SpatialPoint → ℝ := fun point =>
    -(∑ row, second row point (EuclideanSpace.single row 1))
  have hsourceMem : MemLp sourceValue 2 (volume.restrict region) :=
    (memLp_finsetSum _ (fun row _ => (hsecondLp row row).mono_measure
      (Measure.restrict_mono hregion le_rfl))).neg
  let source := hsourceMem.toLp sourceValue
  have hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) - scalarSource point := by
    filter_upwards [hsourceMem.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hregion hequation] with point hpoint hequationPoint
    rw [hpoint]
    dsimp only [sourceValue]
    linarith
  have hsolution : IsLocalWeakSolution laplaceOperator region restricted source :=
    poisson_equation_of_weak_hessian ⟨region, isOpen_ball⟩ restricted hrestricted first second
      hrestrictedGradient (fun row => (hsecond row).mono hregion) source (by
        filter_upwards [hsourceMem.coeFn_toLp] with point hpoint
        rw [hpoint]
        dsimp only [sourceValue]
        ring)
  let originalField := vectorOfClasses (fun row => graph row.succ)
  let restrictedField := vectorOfClasses (fun row => restricted row.succ)
  have hfield : restrictedField =ᵐ[volume.restrict region] originalField := by
    filter_upwards [vectorOfClasses_ae (fun row => restricted row.succ),
      ae_restrict_of_ae_restrict_of_subset hregion (vectorOfClasses_ae (fun row => graph row.succ)),
      ae_all_iff.mpr (fun row : Fin 3 => hcomponents row.succ)] with point hnew hold hcomp
    rw [hnew, hold]
    ext row
    exact hcomp row
  have hfieldNorm : ‖restrictedField‖ ≤ gradientBound := by
    have henergy : ‖restrictedField‖ ^ 2 ≤ ‖originalField‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq restrictedField, L2.inner_def,
        ← real_inner_self_eq_norm_sq originalField, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
      rw [integral_congr_ae (hfield.mono fun point hpoint => by rw [hpoint])]
      apply setIntegral_mono_set
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp originalField).aestronglyMeasurable).mp
          (Lp.memLp originalField))
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hpoint => hregion hpoint)
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp henergy).trans hgradientNorm
  have hsourceMorrey (point : SpatialPoint) (hpoint : point ∈ ball center localRadius)
      (scale : ℝ) (hscale : 0 < scale) (hscaleSmall : scale ≤ localRadius) :
      (∫ other in ball point scale, source other ^ 2) ≤
        poissonConstant * scale ^ (1 + 2 * morreyExponent) := by
    have hsmallRegion : ball point scale ⊆ region := by
      apply ball_subset_ball'
      have hdistance : dist point center < localRadius := hpoint
      change scale + dist point center ≤ 2 * localRadius
      linarith
    have hsmallOriginal := hsmallRegion.trans hregion
    have htrace := hmorrey function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
      hcoefficient hrange hsourceMeasurable hsourceBounded hequation haxisNorm point
      (ball_subset_ball (by linarith : localRadius ≤ radius / 8) hpoint) scale hscale hscaleSmall
    refine le_trans (le_of_eq (integral_congr_ae ?_)) htrace
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmallRegion hsourceMem.coeFn_toLp] with x hx
    rw [hx]
    simp only [sourceValue, neg_sq]
  exact hholder restricted source hsolution hfieldNorm hsourceMorrey function
    (hcontinuous.mono hregion) ((hcomponents 0).trans (ae_restrict_of_ae_restrict_of_subset hregion hvalue))

end

end JSPPenrose.FixedAxis

#print axioms JSPPenrose.FixedAxis.exists_uniform_inhomogeneous_fixed_axis_gradient_holder
