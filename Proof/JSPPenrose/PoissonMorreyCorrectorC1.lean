module

public import JSPPenrose.BoundedPoissonMorreyContinuity
public import JSPPenrose.ClassicalWeakHessianIdentity
public import JSPPenrose.WeakSolutionRestriction

/-! The actual signed Morrey source admits a local C1 Poisson corrector. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section
set_option maxHeartbeats 2300000

open Filter MeasureTheory Metric Set EllipticPdes
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity NonlinearEvans
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology

private theorem restricted_gradient_norm_le
    (domain region : Set SpatialPoint) (hdomain : MeasurableSet domain)
    (graph : H1amb domain) :
    ‖vectorOfClasses (fun row => (localGraphRestriction hdomain region graph) row.succ)‖ ≤
      ‖vectorOfClasses (fun row => graph row.succ)‖ := by
  have hcomponent (row : SpatialIndex) :
      ‖(localGraphRestriction hdomain region graph) row.succ‖ ≤ ‖graph row.succ‖ := by
    change ‖restrictL2 (Ω := region) (extendL2 hdomain (graph row.succ))‖ ≤ _
    exact norm_restrictL2_extendL2_le hdomain _
  have hsquare :
      ‖vectorOfClasses (fun row => (localGraphRestriction hdomain region graph) row.succ)‖ ^ 2 ≤
        ‖vectorOfClasses (fun row => graph row.succ)‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, vectorOfClasses_inner]
    apply Finset.sum_le_sum
    intro row _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hcomponent row)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare

theorem exists_uniform_c1_poisson_morrey_corrector
    (center : SpatialPoint) (radius commonRadius massCoefficient beta : ℝ)
    (hradius : 0 < radius) (hsmall : 16 * radius ≤ commonRadius)
    (hcommonUnit : commonRadius ≤ 1) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 1 < beta) (hbetaUpper : beta ≤ 2) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ∃ exponent > (0 : ℝ), ∃ bound ≥ (0 : ℝ),
      ∀ source : SpatialPoint → ℝ, Measurable source →
        IntegrableOn source (ball center (4 * radius)) →
        (∀ point size, 0 < size → size ≤ commonRadius →
          (volume.withDensity (fun other => ENNReal.ofReal |source other|)) (closedBall point size) ≤
            ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        ∃ function : SpatialPoint → ℝ,
          ContDiffOn ℝ 1 function (ball center innerRadius) ∧
          HolderOnWith (Real.toNNReal bound) (Real.toNNReal exponent)
            (gradient function) (ball center innerRadius) ∧
          (∀ test : SpatialPoint → ℝ, IsTestFn (ball center innerRadius) test →
            (∫ point in ball center innerRadius, inner ℝ (gradient function point) (gradient test point)) =
              ∫ point in ball center innerRadius, source point * test point) := by
  have hcommon : 0 < commonRadius := lt_of_lt_of_le (by positivity : 0 < 16 * radius) hsmall
  have hunit : radius ≤ 1 := by linarith
  have hfourUnit : 4 * radius ≤ 1 := by linarith
  obtain ⟨constant, hconstant, hcorrector⟩ :=
    exists_uniform_bounded_scalar_morrey_correction commonRadius massCoefficient beta
      hcommon hmassCoefficient (by linarith)
  let energyBound := (constant * massCoefficient) * (4 * radius) ^ (1 + 2 * beta)
  have henergyBound : 0 ≤ energyBound := by dsimp only [energyBound]; positivity
  obtain ⟨innerRadius, hinnerRadius, hinnerSmall, exponent, hexponent, bound, hbound, hregularity⟩ :=
    exists_uniform_poisson_morrey_gradient_holder center radius commonRadius massCoefficient beta
      (Real.sqrt energyBound) hradius hunit (by linarith) hmassCoefficient hbeta (Real.sqrt_nonneg _)
  refine ⟨innerRadius, hinnerRadius, hinnerSmall, exponent, hexponent, bound, hbound, ?_⟩
  intro source hsource hintegrable hmorrey
  obtain ⟨correction, hequation, hvalueBound, henergy⟩ := hcorrector center (4 * radius)
    (by positivity) hfourUnit (by linarith) source hsource hintegrable
      (fun point _ size hs hsize => hmorrey point size hs hsize)
  let original := (correction : H1amb (ball center (4 * radius)))
  have horiginal : original ∈ W12 (ball center (4 * radius)) :=
    H01_le_W12 _ correction.property
  obtain ⟨function, hcontinuous, hvalue, _hboundFunction⟩ :=
    exists_bounded_poisson_morrey_continuous_representative center (4 * radius)
      commonRadius massCoefficient beta (constant * (4 * radius) ^ beta)
      (by positivity) (by linarith) hcommon hcommonUnit hmassCoefficient (by linarith) hbetaUpper
      (by positivity) original horiginal source hsource hintegrable hvalueBound hequation hmorrey
  have htwoSubset : ball center (2 * radius) ⊆ ball center (4 * radius) :=
    ball_subset_ball (by linarith)
  have hhalfRadius : 4 * radius / 2 = 2 * radius := by ring
  let graph := localGraphRestriction isOpen_ball.measurableSet (ball center (2 * radius)) original
  have hgraph : graph ∈ W12 (ball center (2 * radius)) :=
    localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      htwoSubset original horiginal
  have hlocalValue : (graph 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center (2 * radius))] function := by
    apply (localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet
      htwoSubset original 0).trans
    simpa only [hhalfRadius] using hvalue.symm
  have hnorm : ‖vectorOfClasses (fun row => original row.succ)‖ ≤ Real.sqrt energyBound := by
    apply (Real.le_sqrt (norm_nonneg _) henergyBound).mpr
    rw [← real_inner_self_eq_norm_sq, vectorOfClasses_inner]
    simpa only [real_inner_self_eq_norm_sq, original, energyBound] using henergy
  have hlocalNorm : ‖vectorOfClasses (fun row => graph row.succ)‖ ≤ Real.sqrt energyBound :=
    (restricted_gradient_norm_le _ _ isOpen_ball.measurableSet original).trans hnorm
  have hgradientEqual : vectorOfClasses (fun row => graph row.succ)
      =ᵐ[volume.restrict (ball center (2 * radius))] vectorOfClasses (fun row => original row.succ) := by
    filter_upwards [vectorOfClasses_ae (fun row => graph row.succ),
      ae_restrict_of_ae_restrict_of_subset htwoSubset (vectorOfClasses_ae (fun row => original row.succ)),
      ae_all_iff.mpr (fun row : SpatialIndex => localGraphRestriction_ae isOpen_ball.measurableSet
        isOpen_ball.measurableSet htwoSubset original row.succ)] with point hg ho hc
    rw [hg, ho]
    ext row
    exact hc row
  have hlocalEquation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center (2 * radius)) test →
      (∫ point in ball center (2 * radius), inner ℝ
        (vectorOfClasses (fun row => graph row.succ) point) (gradient test point)) =
          ∫ point in ball center (2 * radius), source point * test point := by
    intro test htest
    have hrestrict := weak_flux_equation_restrict htwoSubset
      (fun point => vectorOfClasses (fun row => original row.succ) point) source
      (fun test => hequation test test.property)
    apply (integral_congr_ae ?_).trans (hrestrict ⟨test, htest⟩)
    exact hgradientEqual.mono fun point hp => congrArg (fun v => inner ℝ v (gradient test point)) hp
  obtain ⟨hC1, hholder⟩ := hregularity graph source function hgraph hsource
    (hintegrable.mono_set htwoSubset) (by simpa only [hhalfRadius] using hcontinuous)
    hlocalValue hlocalNorm hlocalEquation (fun point _ size hs hsize => hmorrey point size hs hsize)
  refine ⟨function, hC1, hholder, ?_⟩
  have hinnerSubset : ball center innerRadius ⊆ ball center (2 * radius) :=
    ball_subset_ball (by linarith)
  let first := fun (row : SpatialIndex) (point : SpatialPoint) => graph row.succ point
  let : IsFiniteMeasure (volume.restrict (ball center (2 * radius))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hweak := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
    (IntegrableOn.locallyIntegrableOn ((Lp.memLp (graph 0)).integrable (by norm_num)))
    (fun row => IntegrableOn.locallyIntegrableOn ((Lp.memLp (graph row.succ)).integrable (by norm_num)))).mp
      (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph)
  have hclassical := classical_first_partials_of_weak_frechet isOpen_ball function hC1 first
    ((hweak.mono hinnerSubset).congr_ae
      (ae_restrict_of_ae_restrict_of_subset hinnerSubset hlocalValue) Filter.EventuallyEq.rfl)
  have hclassicalVector : vectorOfClasses (fun row => graph row.succ)
      =ᵐ[volume.restrict (ball center innerRadius)] gradient function := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hinnerSubset
        (vectorOfClasses_ae (fun row => graph row.succ)), ae_all_iff.mpr hclassical] with point hv hc
    ext row
    rw [hv]
    change first row point = gradient function point row
    rw [hc row, gradient_coordinate_apply, partialD_eq_partialDerivative]
  intro test htest
  have hrestrict := weak_flux_equation_restrict hinnerSubset
    (fun point => vectorOfClasses (fun row => graph row.succ) point) source
    (fun test => hlocalEquation test test.property)
  apply (integral_congr_ae ?_).trans (hrestrict ⟨test, htest⟩)
  exact hclassicalVector.symm.mono fun point hp => congrArg (fun v => inner ℝ v (gradient test point)) hp

end

end JSPPenrose.CompactFlatHessian
