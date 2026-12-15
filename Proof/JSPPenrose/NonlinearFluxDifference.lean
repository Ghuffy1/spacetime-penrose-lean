module

public import JSPPenrose.NonlinearEvansEnergy
public import JSPPenrose.LocalCoordinateJangFlux

/-!
Finite differences of a strongly monotone flux retain coercivity with
an L2 spatial commutator. The construction uses arbitrary L2 gradient
representatives and the actual coordinate Jang flux.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem difference_quotient_bounds
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first second : V → V) (firstGradient secondGradient : V)
    (step ellipticity lipschitz commutator : ℝ)
    (hstep : step ≠ 0) (hellipticity : 0 < ellipticity)
    (hlipschitz : 0 ≤ lipschitz) (hcommutator : 0 ≤ commutator)
    (hmonotone : ellipticity * ‖firstGradient - secondGradient‖ ^ 2 ≤
      inner ℝ (first firstGradient - first secondGradient) (firstGradient - secondGradient))
    (hlip : ‖first firstGradient - first secondGradient‖ ≤
      lipschitz * ‖firstGradient - secondGradient‖)
    (hspatial : ‖first secondGradient - second secondGradient‖ ≤
      commutator * |step| * ‖secondGradient‖) :
    let differenceGradient := step⁻¹ • (firstGradient - secondGradient)
    let differenceFlux := step⁻¹ • (first firstGradient - second secondGradient)
    ellipticity * ‖differenceGradient‖ ^ 2 ≤
      inner ℝ differenceFlux differenceGradient + commutator * ‖secondGradient‖ * ‖differenceGradient‖ ∧
    ‖differenceFlux‖ ≤ lipschitz * ‖differenceGradient‖ + commutator * ‖secondGradient‖ := by
  dsimp only
  let difference := firstGradient - secondGradient
  let fluxDifference := first firstGradient - second secondGradient
  let error := first secondGradient - second secondGradient
  change ellipticity * ‖difference‖ ^ 2 ≤
    inner ℝ (first firstGradient - first secondGradient) difference at hmonotone
  change ‖error‖ ≤ commutator * |step| * ‖secondGradient‖ at hspatial
  have habs : 0 < |step| := abs_pos.mpr hstep
  have hscale : |step⁻¹| * |step| = 1 := by rw [abs_inv, inv_mul_cancel₀ habs.ne']
  have hsplit : first firstGradient - first secondGradient = fluxDifference - error := by
    dsimp only [fluxDifference, error]
    abel
  have herror : -(inner ℝ error difference) ≤ ‖error‖ * ‖difference‖ := by
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hcoercive : ellipticity * ‖difference‖ ^ 2 ≤
      inner ℝ fluxDifference difference + commutator * |step| * ‖secondGradient‖ * ‖difference‖ := by
    rw [hsplit, inner_sub_left] at hmonotone
    have hproduct := mul_le_mul_of_nonneg_right hspatial (norm_nonneg difference)
    nlinarith
  have hnorm : ‖fluxDifference‖ ≤ lipschitz * ‖difference‖ +
      commutator * |step| * ‖secondGradient‖ := by
    calc
      _ = ‖(first firstGradient - first secondGradient) + error‖ := by
        congr 1
        dsimp only [fluxDifference, error]
        abel
      _ ≤ ‖first firstGradient - first secondGradient‖ + ‖error‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hlip hspatial
  constructor
  · have hscaled := mul_le_mul_of_nonneg_left hcoercive (sq_nonneg |step⁻¹|)
    have hleft : |step⁻¹| ^ 2 * (ellipticity * ‖difference‖ ^ 2) =
        ellipticity * ‖step⁻¹ • difference‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      ring
    have hinner : |step⁻¹| ^ 2 * inner ℝ fluxDifference difference =
        inner ℝ (step⁻¹ • fluxDifference) (step⁻¹ • difference) := by
      rw [real_inner_smul_left, real_inner_smul_right, sq_abs]
      ring
    have hcommutator : |step⁻¹| ^ 2 *
        (commutator * |step| * ‖secondGradient‖ * ‖difference‖) =
        commutator * ‖secondGradient‖ * ‖step⁻¹ • difference‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ = commutator * ‖secondGradient‖ * (|step⁻¹| * |step|) *
            (|step⁻¹| * ‖difference‖) := by ring
        _ = _ := by rw [hscale, mul_one]
    rw [mul_add, hleft, hinner, hcommutator] at hscaled
    exact hscaled
  · calc
      _ = |step⁻¹| * ‖fluxDifference‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |step⁻¹| * (lipschitz * ‖difference‖ +
          commutator * |step| * ‖secondGradient‖) :=
        mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
      _ = lipschitz * ‖step⁻¹ • difference‖ + commutator * ‖secondGradient‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          _ = lipschitz * (|step⁻¹| * ‖difference‖) +
              commutator * (|step⁻¹| * |step|) * ‖secondGradient‖ := by ring
          _ = _ := by rw [hscale, mul_one]

theorem vectorOfClasses_difference_ae
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : MeasurableSet region) (components : Fin dimension → L2D region)
    (direction : Fin dimension) (step : ℝ) :
    vectorOfClasses (fun index => diffQuotD direction step hregion (components index))
      =ᵐ[volume.restrict region] fun point => step⁻¹ •
        (WithLp.toLp 2 (fun index => extendL2 hregion (components index)
          (point + hshift direction step)) - vectorOfClasses components point) := by
  filter_upwards [vectorOfClasses_ae (fun index =>
      diffQuotD direction step hregion (components index)),
    vectorOfClasses_ae components,
    ae_all_iff.mpr (fun index => coeFn_diffQuotD direction step hregion (components index))]
    with point hdifference hvector hcomponents
  rw [hdifference, hvector]
  ext index
  change diffQuotD direction step hregion (components index) point = _
  rw [hcomponents index]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_inv_mul]

theorem extension_vector_ae
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : MeasurableSet region) (components : Fin dimension → L2D region) :
    (fun point => WithLp.toLp 2 (fun index => extendL2 hregion (components index) point))
      =ᵐ[volume] region.indicator (vectorOfClasses components) := by
  have hvector : ∀ᵐ point ∂volume, point ∈ region →
      vectorOfClasses components point = WithLp.toLp 2 (fun index => components index point) :=
    (ae_restrict_iff' hregion).mp (vectorOfClasses_ae components)
  filter_upwards [ae_all_iff.mpr (fun index => coeFn_extendL2 hregion (components index)), hvector]
    with point hcomponents hvector
  by_cases hpoint : point ∈ region
  · rw [Set.indicator_of_mem hpoint, hvector hpoint]
    ext index
    change extendL2 hregion (components index) point = components index point
    rw [hcomponents index, Set.indicator_of_mem hpoint]
  · rw [Set.indicator_of_notMem hpoint]
    ext index
    change extendL2 hregion (components index) point = 0
    rw [hcomponents index, Set.indicator_of_notMem hpoint]

theorem translated_flux_bounds
    {dimension : ℕ} {region controlled : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hregion : MeasurableSet region) (hcutoff : IsTestFn region cutoff)
    (direction : Fin dimension) (step : ℝ) (hstep : step ≠ 0)
    (gradientComponents fluxComponents : Fin dimension → L2D region)
    (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension))
    (ellipticity lipschitz commutator : ℝ)
    (hellipticity : 0 < ellipticity) (hlipschitz : 0 ≤ lipschitz) (hcommutator : 0 ≤ commutator)
    (hflux : ∀ᵐ point ∂volume.restrict region,
      vectorOfClasses fluxComponents point = flux point (vectorOfClasses gradientComponents point))
    (hcontrolled : ∀ point ∈ tsupport cutoff, point ∈ controlled ∧
      point + hshift direction step ∈ controlled ∧ point + hshift direction step ∈ region)
    (hmonotone : ∀ point ∈ controlled, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤
        inner ℝ (flux point first - flux point second) (first - second))
    (hlip : ∀ point ∈ controlled, ∀ first second,
      ‖flux point first - flux point second‖ ≤ lipschitz * ‖first - second‖)
    (hspatial : ∀ first ∈ controlled, ∀ second ∈ controlled, ∀ vector,
      ‖flux first vector - flux second vector‖ ≤ commutator * ‖first - second‖ * ‖vector‖) :
    ∀ᵐ point ∂volume.restrict region, cutoff point ≠ 0 →
      let differenceGradient := vectorOfClasses (fun index =>
        diffQuotD direction step hregion (gradientComponents index)) point
      let differenceFlux := vectorOfClasses (fun index =>
        diffQuotD direction step hregion (fluxComponents index)) point
      ellipticity * ‖differenceGradient‖ ^ 2 ≤ inner ℝ differenceFlux differenceGradient +
        commutator * ‖vectorOfClasses gradientComponents point‖ * ‖differenceGradient‖ ∧
      ‖differenceFlux‖ ≤ lipschitz * ‖differenceGradient‖ +
        commutator * ‖vectorOfClasses gradientComponents point‖ := by
  have hglobalFlux : ∀ᵐ point ∂volume, point ∈ region →
      vectorOfClasses fluxComponents point = flux point (vectorOfClasses gradientComponents point) :=
    (ae_restrict_iff' hregion).mp hflux
  have hshiftNorm : ‖hshift direction step‖ = |step| := by
    simp [hshift, norm_smul, Real.norm_eq_abs]
  filter_upwards [hflux,
    vectorOfClasses_difference_ae hregion gradientComponents direction step,
    vectorOfClasses_difference_ae hregion fluxComponents direction step,
    ae_restrict_of_ae (ae_comp_add_right (hshift direction step)
      (extension_vector_ae hregion gradientComponents)),
    ae_restrict_of_ae (ae_comp_add_right (hshift direction step)
      (extension_vector_ae hregion fluxComponents)),
    ae_restrict_of_ae (ae_comp_add_right (hshift direction step) hglobalFlux)]
    with point hfluxAt hdifferenceGradient hdifferenceFlux hgradientExtension hfluxExtension hshiftFlux hnonzero
  have hsupport : point ∈ tsupport cutoff := subset_tsupport cutoff hnonzero
  obtain ⟨hpoint, hshiftControlled, hshiftRegion⟩ := hcontrolled point hsupport
  have hgradientExtensionAt : WithLp.toLp 2 (fun index => extendL2 hregion (gradientComponents index)
      (point + hshift direction step)) = vectorOfClasses gradientComponents (point + hshift direction step) := by
    simpa only [Set.indicator_of_mem hshiftRegion] using hgradientExtension
  have hfluxExtensionAt : WithLp.toLp 2 (fun index => extendL2 hregion (fluxComponents index)
      (point + hshift direction step)) = vectorOfClasses fluxComponents (point + hshift direction step) := by
    simpa only [Set.indicator_of_mem hshiftRegion] using hfluxExtension
  dsimp only
  rw [hdifferenceGradient, hdifferenceFlux, hgradientExtensionAt, hfluxExtensionAt,
    hfluxAt, hshiftFlux hshiftRegion]
  apply difference_quotient_bounds (flux (point + hshift direction step)) (flux point)
    (vectorOfClasses gradientComponents (point + hshift direction step))
    (vectorOfClasses gradientComponents point) step ellipticity lipschitz commutator
    hstep hellipticity hlipschitz hcommutator (hmonotone _ hshiftControlled _ _) (hlip _ hshiftControlled _ _)
  simpa only [add_sub_cancel_left, hshiftNorm] using
    hspatial (point + hshift direction step) hshiftControlled point hpoint (vectorOfClasses gradientComponents point)

theorem weighted_viscous_flux_vector_lipschitz
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (density : ℝ) (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (viscosity : ℝ) (first second : V) :
    ‖Jang.weightedViscousCoefficientFlux density coefficient viscosity first -
      Jang.weightedViscousCoefficientFlux density coefficient viscosity second‖ ≤
        |density| * (‖coefficient‖ + ‖coefficient‖ ^ 2 / ellipticity +
          |viscosity| * ‖coefficient‖) * ‖first - second‖ := by
  have hnonlinear := (Jang.coefficientFlux_lipschitz coefficient hsymmetric ellipticity
    hellipticity hcoercive).dist_le_mul first second
  rw [dist_eq_norm, dist_eq_norm] at hnonlinear
  have hsplit : Jang.weightedViscousCoefficientFlux density coefficient viscosity first -
      Jang.weightedViscousCoefficientFlux density coefficient viscosity second =
      density • (Jang.coefficientFlux coefficient first - Jang.coefficientFlux coefficient second +
        viscosity • coefficient (first - second)) := by
    simp only [Jang.weightedViscousCoefficientFlux, Jang.viscousCoefficientFlux, map_sub,
      smul_sub, smul_add]
    abel
  rw [hsplit, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |density| * (‖Jang.coefficientFlux coefficient first - Jang.coefficientFlux coefficient second‖ +
        ‖viscosity • coefficient (first - second)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |density| * ((‖coefficient‖ + ‖coefficient‖ ^ 2 / ellipticity) * ‖first - second‖ +
        |viscosity| * (‖coefficient‖ * ‖first - second‖)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg density)
      apply add_le_add hnonlinear
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (coefficient.le_opNorm _) (abs_nonneg viscosity)
    _ = _ := by ring

end

end JSPPenrose.NonlinearEvans

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_jangCoordinateFlux_vector_lipschitz
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target) (viscosity : ℝ) :
    ∃ bound ≥ (0 : ℝ), ∀ point ∈ closedBall center radius, ∀ first second,
      ‖chart.jangCoordinateFlux data viscosity point first -
        chart.jangCoordinateFlux data viscosity point second‖ ≤ bound * ‖first - second‖ := by
  let region := closedBall center radius
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let density := chart.volumeDensity data
  have hcompact : IsCompact region := isCompact_closedBall _ _
  have hnonempty : region.Nonempty := ⟨center, mem_closedBall_self hradius.le⟩
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    chart.principal_uniformlyElliptic_on_compact data region hcompact hnonempty htarget
  obtain ⟨rawCoefficient, hcoefficient⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hpoint => (chart.inverseMetric_contDiffAt data (htarget hpoint)).continuousAt.continuousWithinAt)
  obtain ⟨rawDensity, hdensity⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hpoint => (chart.volumeDensity_contDiffAt data (htarget hpoint)).continuousAt.continuousWithinAt)
  let coefficientBound := max rawCoefficient 0
  let densityBound := max rawDensity 0
  let bound := densityBound * (coefficientBound + coefficientBound ^ 2 / ellipticity +
    |viscosity| * coefficientBound)
  have hcoefficientBound (point : SpatialPoint) (hpoint : point ∈ region) :
      ‖coefficient point‖ ≤ coefficientBound := (hcoefficient point hpoint).trans (le_max_left _ _)
  have hdensityBound (point : SpatialPoint) (hpoint : point ∈ region) :
      |density point| ≤ densityBound := by
    have raw : |density point| ≤ rawDensity := by simpa only [Real.norm_eq_abs] using hdensity point hpoint
    exact raw.trans (le_max_left _ _)
  have hcoefficientNonnegative : 0 ≤ coefficientBound := le_max_right _ _
  have hdensityNonnegative : 0 ≤ densityBound := le_max_right _ _
  refine ⟨bound, by dsimp only [bound]; positivity, ?_⟩
  intro point hpoint first second
  have h := NonlinearEvans.weighted_viscous_flux_vector_lipschitz (density point) (coefficient point)
    (coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data (htarget hpoint)))
    ellipticity hellipticity (hcoercive.coercive point hpoint) viscosity first second
  apply h.trans
  dsimp only [bound]
  gcongr
  · exact hdensityBound point hpoint
  · exact hcoefficientBound point hpoint
  · exact hcoefficientBound point hpoint
  · exact hcoefficientBound point hpoint

end

end JSPPenrose.SmoothCoordinateChart
