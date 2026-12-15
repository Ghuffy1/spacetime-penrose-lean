module

public import JSPPenrose.ManifoldLocalizationEnergy
public import JSPPenrose.LocalChartMeasureDomination
public import JSPPenrose.ScalarEnergyEstimate
public import JSPPenrose.CoordinateRegularizedNormDerivative

/-!
The Euclidean H1 density of an actual scalar pullback is equivalent to
the intrinsic H1 density on each fixed compact coordinate set. The
constants are selected before the scalar function.

Local intrinsic volume comparison then bounds the coordinate H1 energy
of every compactly supported smooth scalar. The final neighborhood is
chosen from the actual metric and interior chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def coordinateH1Density (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  function point ^ 2 + ‖gradient function point‖ ^ 2

theorem coordinateH1Density_nonneg (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    0 ≤ coordinateH1Density function point :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

namespace SmoothCoordinateChart

theorem coordinateH1Density_continuousOn (chart : SmoothCoordinateChart M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContinuousOn (coordinateH1Density (function ∘ chart.chart.symm)) chart.chart.target := by
  intro point hpoint
  have hsmooth := chart.scalar_contDiffAt function hfunction hpoint
  have hgradient : ContinuousAt (gradient (function ∘ chart.chart.symm)) point := by
    change ContinuousAt (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ (function ∘ chart.chart.symm) other)) point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
      (hsmooth.continuousAt_fderiv (by simp))
  exact ((hsmooth.continuousAt.pow 2).add (hgradient.norm.pow 2)).continuousWithinAt

theorem coordinate_gradient_square_le_of_ellipticity
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point))
    (hpoint : point ∈ chart.chart.target) {ellipticity : ℝ} (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
      ⟪coordinatePrincipal (chart.metricInCoordinates data) point vector, vector⟫) :
    ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 ≤
      ellipticity⁻¹ * data.tangentNorm (chart.chart.symm point)
        (data.gradient function (chart.chart.symm point)) ^ 2 := by
  have hidentity := chart.gradientNorm_sq_eq_coordinate_inner_at data function hpoint hfunction
  have hlower := hcoercive (gradient (function ∘ chart.chart.symm) point)
  rw [← hidentity] at hlower
  have h := (le_div_iff₀ hellipticity).mpr (by simpa only [mul_comm] using hlower)
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem exists_uniform_coordinate_gradient_square_comparison
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hnonempty : compact.Nonempty) (htarget : compact ⊆ chart.chart.target) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
        ∀ point ∈ compact,
          ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 ≤
            constant * data.tangentNorm (chart.chart.symm point)
              (data.gradient function (chart.chart.symm point)) ^ 2 := by
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compact hcompact hnonempty htarget
  refine ⟨ellipticity⁻¹, inv_pos.mpr hellipticity, ?_⟩
  intro function hfunction point hpoint
  exact chart.coordinate_gradient_square_le_of_ellipticity data function
    (hfunction.mdifferentiableAt (by simp)) (htarget hpoint) hellipticity
    (hcoercive.coercive point hpoint)

theorem exists_uniform_coordinate_H1_density_comparison
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hnonempty : compact.Nonempty) (htarget : compact ⊆ chart.chart.target) :
    ∃ forward reverse : ℝ, 1 ≤ forward ∧ 1 ≤ reverse ∧
      ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
        ∀ point ∈ compact,
          coordinateH1Density (function ∘ chart.chart.symm) point ≤
            forward * data.scalarH1Density function (chart.chart.symm point) ∧
          data.scalarH1Density function (chart.chart.symm point) ≤
            reverse * coordinateH1Density (function ∘ chart.chart.symm) point := by
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compact hcompact hnonempty htarget
  have hprincipal : ContinuousOn (coordinatePrincipal (chart.metricInCoordinates data)) compact := by
    have hinverse : ContinuousOn (fun point => (chart.metricInCoordinates data point)⁻¹) compact := by
      intro point hpoint
      have hinverseAt := contDiffAt_tensor_inverse
        (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
        (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne'
      exact hinverseAt.continuousAt.continuousWithinAt
    exact RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverse
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hprincipal
  refine ⟨max 1 ellipticity⁻¹, max 1 bound, le_max_left _ _, le_max_left _ _, ?_⟩
  intro function hfunction point hpoint
  have hidentity := chart.gradientNorm_sq_eq_coordinate_inner_at data function
    (htarget hpoint) (hfunction.mdifferentiableAt (by simp))
  have hlower := hcoercive.coercive point hpoint (gradient (function ∘ chart.chart.symm) point)
  rw [← hidentity] at hlower
  have hgradientLower : ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 ≤
      ellipticity⁻¹ * data.tangentNorm (chart.chart.symm point)
        (data.gradient function (chart.chart.symm point)) ^ 2 := by
    have h := (le_div_iff₀ hellipticity).mpr (by simpa only [mul_comm] using hlower)
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hgradientUpper : data.tangentNorm (chart.chart.symm point)
      (data.gradient function (chart.chart.symm point)) ^ 2 ≤
        bound * ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 := by
    rw [hidentity]
    calc
      _ ≤ ‖coordinatePrincipal (chart.metricInCoordinates data) point
          (gradient (function ∘ chart.chart.symm) point)‖ *
            ‖gradient (function ∘ chart.chart.symm) point‖ := real_inner_le_norm _ _
      _ ≤ (‖coordinatePrincipal (chart.metricInCoordinates data) point‖ *
          ‖gradient (function ∘ chart.chart.symm) point‖) *
            ‖gradient (function ∘ chart.chart.symm) point‖ :=
        mul_le_mul_of_nonneg_right
          ((coordinatePrincipal (chart.metricInCoordinates data) point).le_opNorm _)
          (norm_nonneg _)
      _ = ‖coordinatePrincipal (chart.metricInCoordinates data) point‖ *
          ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 := by ring
      _ ≤ bound * ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hbound point hpoint) (sq_nonneg _)
  constructor
  · change function (chart.chart.symm point) ^ 2 +
        ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 ≤ _
    unfold SmoothInitialData.scalarH1Density
    rw [mul_add]
    exact add_le_add
      (by nlinarith [le_max_left (1 : ℝ) ellipticity⁻¹,
        sq_nonneg (function (chart.chart.symm point))])
      (hgradientLower.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  · unfold SmoothInitialData.scalarH1Density coordinateH1Density
    dsimp only [Function.comp_apply]
    rw [mul_add]
    exact add_le_add
      (by nlinarith [le_max_left (1 : ℝ) bound,
        sq_nonneg (function (chart.chart.symm point))])
      (hgradientUpper.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end SmoothCoordinateChart

section Integral

variable [T2Space M]

local instance intrinsicCoordinateEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicCoordinateEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

namespace SmoothInitialData

theorem gradient_square_integrable (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : HasCompactSupport function) :
    Integrable (fun point => data.tangentNorm point (data.gradient function point) ^ 2) data.volume := by
  have henergy := data.scalarH1Density_integrable function hfunction hsupport
  have hcontinuous := (data.gradientNorm_continuous function hfunction).pow 2
  apply henergy.mono' hcontinuous.aestronglyMeasurable
  exact Eventually.of_forall fun point => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change data.tangentNorm point (data.gradient function point) ^ 2 ≤
      function point ^ 2 + data.tangentNorm point (data.gradient function point) ^ 2
    exact le_add_of_nonneg_left (sq_nonneg (function point))

end SmoothInitialData

namespace SmoothCoordinateChart

theorem coordinate_gradient_square_integral_le_of_inverse_measure_bound
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (htarget : compact ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ compact, inverse point = chart.chart.symm point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict compact) ≤ measureBound • data.volume)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : HasCompactSupport function)
    (hpointwise : ∀ point ∈ compact,
      ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 ≤
        constant * data.tangentNorm (chart.chart.symm point)
          (data.gradient function (chart.chart.symm point)) ^ 2) :
    (∫ point in compact, ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2) ≤
      constant * measureBound.toReal *
        ∫ point, data.tangentNorm point (data.gradient function point) ^ 2 ∂data.volume := by
  let intrinsic := fun point => data.tangentNorm point (data.gradient function point) ^ 2
  have hgradient : ContinuousOn (fun point => ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2)
      compact := by
    intro point hpoint
    have hsmooth := chart.scalar_contDiffAt function hfunction (htarget hpoint)
    have hcontinuous : ContinuousAt (gradient (function ∘ chart.chart.symm)) point := by
      change ContinuousAt (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderiv ℝ (function ∘ chart.chart.symm) other)) point
      exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
        (hsmooth.continuousAt_fderiv (by simp))
    exact (hcontinuous.norm.pow 2).continuousWithinAt
  have hcoordinate : IntegrableOn (fun point => ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2)
      compact volume := hgradient.integrableOn_compact hcompact
  have hintrinsic : Integrable intrinsic data.volume := data.gradient_square_integrable function hfunction hsupport
  have hscaled := hintrinsic.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hdomination
  have hpullback : Integrable (fun point => intrinsic (inverse point)) (volume.restrict compact) := by
    simpa only [Function.comp_def] using hmapped.comp_measurable hinverse
  have hmapIntegral : (∫ point in compact, intrinsic (inverse point)) ≤
      measureBound.toReal * ∫ point, intrinsic point ∂data.volume := by
    calc
      _ = ∫ point, intrinsic point ∂Measure.map inverse (volume.restrict compact) :=
        (integral_map hinverse.aemeasurable hmapped.aestronglyMeasurable).symm
      _ ≤ ∫ point, intrinsic point ∂measureBound • data.volume :=
        integral_mono_measure hdomination (Eventually.of_forall fun point => sq_nonneg _) hscaled
      _ = _ := by
        rw [integral_smul_measure]
        rfl
  calc
    _ ≤ ∫ point in compact, constant * intrinsic (inverse point) := by
      apply integral_mono_ae hcoordinate (hpullback.const_mul constant)
      filter_upwards [ae_restrict_mem hcompact.measurableSet] with point hpoint
      rw [hinverseEq point hpoint]
      exact hpointwise point hpoint
    _ = constant * ∫ point in compact, intrinsic (inverse point) := integral_const_mul _ _
    _ ≤ constant * (measureBound.toReal * ∫ point, intrinsic point ∂data.volume) :=
      mul_le_mul_of_nonneg_left hmapIntegral hconstant
    _ = _ := by ring

theorem coordinate_H1_integral_le_of_inverse_measure_bound
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (htarget : compact ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ compact, inverse point = chart.chart.symm point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict compact) ≤ measureBound • data.volume)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : HasCompactSupport function)
    (hpointwise : ∀ point ∈ compact,
      coordinateH1Density (function ∘ chart.chart.symm) point ≤
        constant * data.scalarH1Density function (chart.chart.symm point)) :
    (∫ point in compact, coordinateH1Density (function ∘ chart.chart.symm) point) ≤
      constant * measureBound.toReal * data.scalarH1Energy function := by
  have hcoordinate : IntegrableOn (coordinateH1Density (function ∘ chart.chart.symm))
      compact volume := by
    have hcontinuous := (chart.coordinateH1Density_continuousOn function hfunction).mono htarget
    exact hcontinuous.integrableOn_compact hcompact
  have hintrinsic := data.scalarH1Density_integrable function hfunction hsupport
  have hscaled : Integrable (data.scalarH1Density function) (measureBound • data.volume) :=
    hintrinsic.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hdomination
  have hpullback : Integrable (fun point => data.scalarH1Density function (inverse point))
      (volume.restrict compact) := by
    simpa only [Function.comp_def] using hmapped.comp_measurable hinverse
  have hmapIntegral :
      (∫ point in compact, data.scalarH1Density function (inverse point)) ≤
        measureBound.toReal * data.scalarH1Energy function := by
    calc
      _ = ∫ point, data.scalarH1Density function point
          ∂Measure.map inverse (volume.restrict compact) :=
        (integral_map hinverse.aemeasurable hmapped.aestronglyMeasurable).symm
      _ ≤ ∫ point, data.scalarH1Density function point ∂measureBound • data.volume :=
        integral_mono_measure hdomination
          (Eventually.of_forall (data.scalarH1Density_nonneg function)) hscaled
      _ = _ := by
        rw [integral_smul_measure]
        rfl
  calc
    _ ≤ ∫ point in compact, constant * data.scalarH1Density function (inverse point) := by
      apply integral_mono_ae hcoordinate (hpullback.const_mul constant)
      filter_upwards [ae_restrict_mem hcompact.measurableSet] with point hpoint
      rw [hinverseEq point hpoint]
      exact hpointwise point hpoint
    _ = constant * ∫ point in compact, data.scalarH1Density function (inverse point) :=
      integral_const_mul _ _
    _ ≤ constant * (measureBound.toReal * data.scalarH1Energy function) :=
      mul_le_mul_of_nonneg_left hmapIntegral hconstant
    _ = _ := by ring

theorem intrinsic_H1_integral_le_of_forward_measure_bound
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact)
    (hsource : compact ⊆ chart.chart.source)
    (coordinate : M → SpatialPoint) (hcoordinate : Measurable coordinate)
    (hcoordinateEq : ∀ point ∈ compact, coordinate point = chart.chart point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map coordinate (data.volume.restrict compact) ≤
      measureBound • volume.restrict (chart.chart '' compact))
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hpointwise : ∀ point ∈ chart.chart '' compact,
      data.scalarH1Density function (chart.chart.symm point) ≤
        constant * coordinateH1Density (function ∘ chart.chart.symm) point) :
    (∫ point in compact, data.scalarH1Density function point ∂data.volume) ≤
      constant * measureBound.toReal *
        ∫ point in chart.chart '' compact, coordinateH1Density (function ∘ chart.chart.symm) point := by
  let target := chart.chart '' compact
  have htargetCompact : IsCompact target :=
    hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hsource)
  have htarget : target ⊆ chart.chart.target := by
    rintro point ⟨original, horiginal, rfl⟩
    exact chart.chart.map_source (hsource horiginal)
  have hcontinuous := (chart.coordinateH1Density_continuousOn function hfunction).mono htarget
  have hintegrable : Integrable (coordinateH1Density (function ∘ chart.chart.symm))
      (volume.restrict target) := hcontinuous.integrableOn_compact htargetCompact
  have hscaled := hintegrable.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hdomination
  have hpullback : Integrable
      (fun point => coordinateH1Density (function ∘ chart.chart.symm) (coordinate point))
      (data.volume.restrict compact) := by
    simpa only [Function.comp_def] using hmapped.comp_measurable hcoordinate
  have hmapIntegral :
      (∫ point in compact,
        coordinateH1Density (function ∘ chart.chart.symm) (coordinate point) ∂data.volume) ≤
          measureBound.toReal *
            ∫ point in target, coordinateH1Density (function ∘ chart.chart.symm) point := by
    calc
      _ = ∫ point, coordinateH1Density (function ∘ chart.chart.symm) point
          ∂Measure.map coordinate (data.volume.restrict compact) :=
        (integral_map hcoordinate.aemeasurable hmapped.aestronglyMeasurable).symm
      _ ≤ ∫ point, coordinateH1Density (function ∘ chart.chart.symm) point
          ∂measureBound • volume.restrict target :=
        integral_mono_measure hdomination
          (Eventually.of_forall (coordinateH1Density_nonneg _)) hscaled
      _ = _ := by
        rw [integral_smul_measure]
        rfl
  have hintrinsic : IntegrableOn (data.scalarH1Density function) compact data.volume := by
    let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
    exact (data.scalarH1Density_continuous function hfunction).continuousOn.integrableOn_compact hcompact
  calc
    _ ≤ ∫ point in compact,
        constant * coordinateH1Density (function ∘ chart.chart.symm) (coordinate point) ∂data.volume := by
      apply integral_mono_ae hintrinsic (hpullback.const_mul constant)
      filter_upwards [ae_restrict_mem hcompact.measurableSet] with point hpoint
      rw [hcoordinateEq point hpoint]
      have hbound := hpointwise (chart.chart point) ⟨point, hpoint, rfl⟩
      rwa [chart.chart.left_inv (hsource hpoint)] at hbound
    _ = constant * ∫ point in compact,
        coordinateH1Density (function ∘ chart.chart.symm) (coordinate point) ∂data.volume :=
      integral_const_mul _ _
    _ ≤ constant * (measureBound.toReal *
        ∫ point in target, coordinateH1Density (function ∘ chart.chart.symm) point) :=
      mul_le_mul_of_nonneg_left hmapIntegral hconstant
    _ = _ := by ring

end SmoothCoordinateChart

theorem exists_interior_coordinate_gradient_energy_neighborhood
    (data : SmoothInitialData M) (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      neighborhood ⊆ (interiorSmoothCoordinateChart center).chart.source ∧
      ∀ compact : Set M, IsCompact compact → compact ⊆ neighborhood →
        ∃ constant : ℝ, 0 ≤ constant ∧
          ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
            HasCompactSupport function →
            (∫ point in (interiorSmoothCoordinateChart center).chart '' compact,
              ‖gradient (function ∘ (interiorSmoothCoordinateChart center).chart.symm) point‖ ^ 2) ≤
              constant * ∫ point, data.tangentNorm point (data.gradient function point) ^ 2
                ∂data.volume := by
  obtain ⟨region, hregion, hcenterRegion, hsource, forward, inverseBound,
    hforward, _hinverseBound, coordinate, inverse, _hcoordinate, hinverse,
    _hcoordinateEq, hinverseEq, _hcoordinateMeasure, hinverseMeasure⟩ :=
    data.exists_local_chart_measure_dominations center
  let chart := interiorSmoothCoordinateChart center
  let neighborhood := region ∩ chart.chart.source
  refine ⟨neighborhood, hregion.inter chart.chart.open_source,
    ⟨hcenterRegion, mem_interiorSmoothCoordinateChart_source hcenter⟩, inter_subset_right, ?_⟩
  intro compact hcompact hcompactNeighborhood
  have hcompactSource : compact ⊆ chart.chart.source := hcompactNeighborhood.trans inter_subset_right
  have hcompactRegion : compact ⊆ region := hcompactNeighborhood.trans inter_subset_left
  let target := chart.chart '' compact
  have htargetCompact : IsCompact target :=
    hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hcompactSource)
  have htargetSubset : target ⊆ chart.chart.target := by
    rintro point ⟨original, horiginal, rfl⟩
    exact chart.chart.map_source (hcompactSource horiginal)
  have htargetRegion : target ⊆ (extChartAt (𝓡∂ 3) center) '' region := by
    rintro point ⟨original, horiginal, rfl⟩
    exact ⟨original, hcompactRegion horiginal, rfl⟩
  have hdomination : Measure.map inverse (volume.restrict target) ≤ forward • data.volume := by
    calc
      _ ≤ Measure.map inverse
          (volume.restrict ((extChartAt (𝓡∂ 3) center) '' region)) :=
        Measure.map_mono (Measure.restrict_mono htargetRegion le_rfl) hinverse
      _ ≤ forward • data.volume.restrict region := hinverseMeasure
      _ ≤ forward • data.volume := by
        gcongr
        exact Measure.restrict_le_self
  by_cases hempty : target = ∅
  · refine ⟨0, le_rfl, ?_⟩
    intro function hfunction hsupport
    change (∫ point in target, ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2) ≤ _
    rw [hempty, setIntegral_empty, zero_mul]
  · obtain ⟨gradientBound, hgradientBound, hcomparison⟩ :=
      chart.exists_uniform_coordinate_gradient_square_comparison data target htargetCompact
        (Set.nonempty_iff_ne_empty.mpr hempty) htargetSubset
    refine ⟨gradientBound * forward.toReal,
      mul_nonneg hgradientBound.le ENNReal.toReal_nonneg, ?_⟩
    intro function hfunction hsupport
    exact chart.coordinate_gradient_square_integral_le_of_inverse_measure_bound data target htargetCompact
      htargetSubset inverse hinverse
      (fun point hpoint => hinverseEq point (htargetRegion hpoint)) forward hforward hdomination
      gradientBound hgradientBound.le function hfunction hsupport
      (hcomparison function hfunction)

theorem exists_interior_coordinate_H1_energy_neighborhood
    (data : SmoothInitialData M) (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      neighborhood ⊆ (interiorSmoothCoordinateChart center).chart.source ∧
      ∀ compact : Set M, IsCompact compact → compact ⊆ neighborhood →
        ∃ constant : ℝ, 0 ≤ constant ∧
          ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
            HasCompactSupport function →
            (∫ point in (interiorSmoothCoordinateChart center).chart '' compact,
              coordinateH1Density
                (function ∘ (interiorSmoothCoordinateChart center).chart.symm) point) ≤
              constant * data.scalarH1Energy function := by
  obtain ⟨region, hregion, hcenterRegion, hsource, forward, inverseBound,
    hforward, _hinverseBound, coordinate, inverse, _hcoordinate, hinverse,
    _hcoordinateEq, hinverseEq, _hcoordinateMeasure, hinverseMeasure⟩ :=
    data.exists_local_chart_measure_dominations center
  let chart := interiorSmoothCoordinateChart center
  let neighborhood := region ∩ chart.chart.source
  refine ⟨neighborhood, hregion.inter chart.chart.open_source,
    ⟨hcenterRegion, mem_interiorSmoothCoordinateChart_source hcenter⟩, inter_subset_right, ?_⟩
  intro compact hcompact hcompactNeighborhood
  have hcompactSource : compact ⊆ chart.chart.source := hcompactNeighborhood.trans inter_subset_right
  have hcompactRegion : compact ⊆ region := hcompactNeighborhood.trans inter_subset_left
  let target := chart.chart '' compact
  have htargetCompact : IsCompact target :=
    hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hcompactSource)
  have htargetSubset : target ⊆ chart.chart.target := by
    rintro point ⟨original, horiginal, rfl⟩
    exact chart.chart.map_source (hcompactSource horiginal)
  have htargetRegion : target ⊆ (extChartAt (𝓡∂ 3) center) '' region := by
    rintro point ⟨original, horiginal, rfl⟩
    exact ⟨original, hcompactRegion horiginal, rfl⟩
  have hdomination : Measure.map inverse (volume.restrict target) ≤ forward • data.volume := by
    calc
      _ ≤ Measure.map inverse
          (volume.restrict ((extChartAt (𝓡∂ 3) center) '' region)) :=
        Measure.map_mono (Measure.restrict_mono htargetRegion le_rfl) hinverse
      _ ≤ forward • data.volume.restrict region := hinverseMeasure
      _ ≤ forward • data.volume := by
        gcongr
        exact Measure.restrict_le_self
  by_cases hempty : target = ∅
  · refine ⟨0, le_rfl, ?_⟩
    intro function hfunction hsupport
    change (∫ point in target, coordinateH1Density (function ∘ chart.chart.symm) point) ≤ _
    rw [hempty, setIntegral_empty, zero_mul]
  · obtain ⟨densityBound, _reverseBound, hdensityBound, _hreverseBound, hcomparison⟩ :=
      chart.exists_uniform_coordinate_H1_density_comparison data target htargetCompact
        (Set.nonempty_iff_ne_empty.mpr hempty) htargetSubset
    refine ⟨densityBound * forward.toReal,
      mul_nonneg (le_trans zero_le_one hdensityBound) ENNReal.toReal_nonneg, ?_⟩
    intro function hfunction hsupport
    exact chart.coordinate_H1_integral_le_of_inverse_measure_bound data target htargetCompact
      htargetSubset inverse hinverse
      (fun point hpoint => hinverseEq point (htargetRegion hpoint)) forward hforward hdomination
      densityBound (le_trans zero_le_one hdensityBound) function hfunction hsupport
      (fun point hpoint => (hcomparison function hfunction point hpoint).1)

end Integral

end

end JSPPenrose
