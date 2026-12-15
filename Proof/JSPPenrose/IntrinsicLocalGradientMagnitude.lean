module

public import JSPPenrose.IntrinsicLocalSourceIdentity
public import JSPPenrose.IntrinsicGradientMagnitude

/-!
Local coordinates for the completed intrinsic gradient magnitude, including
balls crossing the artificial boundary of the smooth-generator domain.
The generator identity uses gradientMagnitude_coe, whose support proof has
already removed the closure-domain indicator.

The proof uses the project's MetricSourceNormalization and the attributed
EllipticPdes.H1Graph API. The latter is by Alejandro Soto Franco and is
distributed with its retained Apache 2.0 license in the existing port.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localMagnitudeMeasurableSpace : MeasurableSpace M := borel M
local instance localMagnitudeBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.exists_local_gradientMagnitude_identity
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) :
    ∃ localMagnitude : IntrinsicH1 data domain hcompact → L2D (ball base radius),
      Continuous localMagnitude ∧
      (∀ function, ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
          (IntrinsicH1.gradientMagnitude data hcompact function) = localMagnitude function) ∧
      ∀ function, (localMagnitude function : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] fun point =>
          RegularizedNorm.metricValue (coordinatePrincipal (chart.metricInCoordinates data) point)
            (coordinateGradientMap (ball base radius) (localGraph function) point) 0 := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hsubset : region ⊆ compact := ball_subset_closedBall
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have hnonempty : compact.Nonempty := ⟨base, mem_closedBall_self hradius.le⟩
  have hcoefficientContinuous : ContinuousOn coefficient compact := by
    have hinv : ContinuousOn (fun point => (chart.metricInCoordinates data point)⁻¹) compact := by
      intro point hpoint
      exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
        (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact hmatrix.comp_continuousOn hinv
  obtain ⟨rawBound, hrawBound⟩ := hclosed.exists_bound_of_continuousOn hcoefficientContinuous
  let bound := max 0 rawBound
  have hbound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ bound := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact (hrawBound point (hsubset hpoint)).trans (le_max_right _ _)
  obtain ⟨ellipticity, hellipticity, helliptic⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compact hclosed hnonempty htarget
  have hcoercive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient point vector, vector⟫ := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact helliptic.coercive point (hsubset hpoint)
  have hcoefficientMeasurable : AEStronglyMeasurable coefficient measure :=
    (hcoefficientContinuous.mono hsubset).aestronglyMeasurable hregion
  have hone : AEStronglyMeasurable (fun _ : SpatialPoint => (1 : ℝ)) measure :=
    aestronglyMeasurable_const
  have honeBound : ∀ᵐ _point ∂measure, |(1 : ℝ)| ≤ 1 :=
    Eventually.of_forall (fun _ => by norm_num)
  let gradientMap := (coordinateGradientMap region).comp localGraph
  let sourceMap := RegularizedNorm.homogeneousMetricSourceL2 coefficient hcoefficientMeasurable
    bound (le_max_left _ _) hbound (fun _ => 1) hone 1 honeBound
  let localMagnitude := fun function => sourceMap (gradientMap function)
  have hcontinuous : Continuous localMagnitude :=
    (RegularizedNorm.homogeneousMetricSourceL2_lipschitzWith coefficient hcoefficientMeasurable
      ellipticity bound hellipticity (le_max_left _ _) hbound hcoercive
      (fun _ => 1) hone 1 zero_le_one honeBound).continuous.comp gradientMap.continuous
  have hformula (function : IntrinsicH1 data domain hcompact) :
      (localMagnitude function : SpatialPoint → ℝ) =ᵐ[measure]
        fun point => RegularizedNorm.metricValue (coefficient point) (gradientMap function point) 0 := by
    simpa only [one_mul] using RegularizedNorm.homogeneousMetricSourceL2_coeFn
      coefficient hcoefficientMeasurable bound (le_max_left _ _) hbound
      (fun _ => 1) hone 1 honeBound (gradientMap function)
  let pullback := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
  have hquasi : QuasiMeasurePreserving inverse measure data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hequality (function : IntrinsicH1 data domain hcompact) :
      pullback (IntrinsicH1.gradientMagnitude data hcompact function) = localMagnitude function := by
    refine UniformSpace.Completion.induction_on function
      (isClosed_eq (pullback.continuous.comp (IntrinsicH1.gradientMagnitude_continuous data hcompact))
        hcontinuous) ?_
    intro generator
    let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (EnergyGenerator.toSmooth data hcompact generator).property.1
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ chart.chart.symm) region := by
      intro point hpoint
      exact ((chart.scalar_contDiffAt scalar hscalar (htarget (hsubset hpoint))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hpullvalue := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalvalue := hvalue (generator : IntrinsicH1 data domain hcompact)
    rw [IntrinsicH1.valueMap_coe] at hlocalvalue
    have hscalarValue : (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[measure] scalar ∘ chart.chart.symm := by
      filter_upwards [hlocalvalue, hpullvalue, ae_restrict_mem hregion] with point hlocal hglobal hpoint
      rw [hlocal]
      change EnergyGenerator.valueLp data hcompact generator (chart.chart.symm point) = _
      have hglobal' : EnergyGenerator.valueLp data hcompact generator (inverse point) =
          scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hpartials := coordinate_partials_eq_of_mem_W12 isOpen_ball
      (localGraph (generator : IntrinsicH1 data domain hcompact)) (hgraph _) _ hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) =ᵐ[measure] gradient (scalar ∘ chart.chart.symm) := by
      filter_upwards [coordinateGradientMap_ae region (localGraph (generator : IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr hpartials] with point hvector hpartial
      change (coordinateGradientMap region
        (localGraph (generator : IntrinsicH1 data domain hcompact)) : SpatialPoint → SpatialPoint) point = _
      rw [hvector]
      ext direction
      exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    have hsource := hquasi.ae_eq_comp (EnergyGenerator.gradientSizeLp_ae data hcompact generator)
    apply Lp.ext
    filter_upwards [ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.gradientMagnitude data hcompact generator), hsource, hformula generator,
      hgradient, ae_restrict_mem hregion] with point hpull hsourceAt hlocal hgrad hpoint
    change EnergyGenerator.gradientSizeLp data hcompact generator (inverse point) =
      EnergyGenerator.gradientSize data hcompact generator (inverse point) at hsourceAt
    change pullback (IntrinsicH1.gradientMagnitude data hcompact generator) point = localMagnitude generator point
    rw [hpull, IntrinsicH1.gradientMagnitude_coe, hsourceAt, hinverseEq hpoint, hlocal, hgrad]
    change data.tangentNorm (chart.chart.symm point) (data.gradient scalar (chart.chart.symm point)) =
      RegularizedNorm.metricValue (coefficient point) (gradient (scalar ∘ chart.chart.symm) point) 0
    unfold RegularizedNorm.metricValue
    rw [← chart.gradientNorm_sq_eq_coordinate_inner_at data scalar (htarget (hsubset hpoint))
      (hscalar.mdifferentiableAt (by simp)), zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  exact ⟨localMagnitude, hcontinuous, hequality, hformula⟩

end JSPPenrose.ManifoldMixedGraph
