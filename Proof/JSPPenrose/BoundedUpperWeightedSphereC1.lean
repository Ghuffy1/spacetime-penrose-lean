module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.UpperWeightedSphereC1
public import JSPPenrose.ReflectedWithinC1Lipschitz
public import JSPPenrose.ReflectedViscousCoefficients
public import JSPPenrose.CompactUpperCoefficientBounds

/-! C1 upper fields and zero mixed face entries give a C1 representative
of the original weighted upper H01 equation. -/

@[expose] public section

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section
open scoped NNReal
set_option maxHeartbeats 1400000

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundedUpperSphereC1MeasurableSpace : MeasurableSpace M := borel M
local instance boundedUpperSphereC1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_C1_coordinate_representative_of_bounded_upper_sphere_data
    (data : SmoothInitialData M) {domain : Set M}
    (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (hinside : ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) outerRadius,
      chart.chart.symm point ∈ domain)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hcutoffSource : tsupport cutoff ⊆ chart.chart.source)
    (hone : ∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 4),
      cutoff (chart.chart.symm point) = 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1 (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hcutoffSource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (hdirichlet : ∀ function, localGraph function ∈ H01 (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hmatrix : ContinuousOn (chart.weightedPrincipal data coefficient.tensor coefficient.weight)
      (closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0))
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      (chart.weightedPrincipal data coefficient.tensor coefficient.weight point).PosDef)
    (hmatrixC1 : ContDiffWithinAt ℝ 1 (fun point =>
      Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point))
      (closedUpperHalfSpace 0) 0)
    (hmixed : ∀ row column, ¬(row = 0 ↔ column = 0) →
      ∀ point ∈ ball (0 : SpatialPoint) outerRadius, point 0 = 0 →
        chart.weightedPrincipal data coefficient.tensor coefficient.weight point row column = 0)
    (source : M → ℝ) (hsource : ContinuousOn source domain)
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hsourceNorm : ∀ point ∈ domain, |source point| ≤ sourceBound)
    (drift : SpatialVectorField M)
    (hdrift : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point)
    (hcoordinateDrift : ContinuousOn (chart.weightedDrift data drift)
      (closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0))
    (hdriftC1 : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 (chart.weightedDrift data drift) (closedUpperHalfSpace 0) point)
    (boundaryLoad : M → ℝ) (value : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact value test =
        -(∫ point in domain, source point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (drift point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
          boundaryLoad point ∂data.surfaceAreaMeasure)) :
    ∃ radius > (0 : ℝ), radius ≤ outerRadius / 4 ∧
      ∃ representative : SpatialPoint → ℝ,
        ContDiffOn ℝ 1 representative (ball (0 : SpatialPoint) radius) ∧
        (representative =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
          (localGraph value 0 : SpatialPoint → ℝ)) ∧
        (∀ point ∈ ball (0 : SpatialPoint) radius, point 0 = 0 → representative point = 0) ∧
      ∀ row, ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
        ∀ first ∈ ball (0 : SpatialPoint) radius,
        ∀ last ∈ ball (0 : SpatialPoint) radius,
          |partialD row representative last - partialD row representative first| ≤
            constant * dist last first ^ exponent := by
  let compact := closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0
  have hcompactCoordinates : IsCompact compact :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hdensity : ContinuousOn (chart.volumeDensity data) compact := by
    intro point hp
    exact (chart.volumeDensity_contDiffAt data (htarget hp.1)).continuousAt.continuousWithinAt
  obtain ⟨densityBound, hdensityBound⟩ := hcompactCoordinates.exists_bound_of_continuousOn hdensity
  obtain ⟨ellipticity, hellipticity, matrixBound, hmatrixBound, driftBound, hdriftBound,
      _zeroBound, _hzeroBound, hbounds⟩ := exists_compact_upper_coefficient_bounds 0 outerRadius houter.le
    (chart.weightedPrincipal data coefficient.tensor coefficient.weight)
    (chart.weightedDrift data drift) (fun _ => 0) hmatrix hcoordinateDrift continuousOn_const hpositive
  let originalMatrix := chart.weightedPrincipal data coefficient.tensor coefficient.weight
  have hentry (point : SpatialPoint) (row column : SpatialIndex) :
      Elliptic.matrixCLM (originalMatrix point) (spatialDirection column) row =
        originalMatrix point row column := by
    simp [Elliptic.matrixCLM_apply, spatialDirection, EuclideanSpace.single,
      PiLp.single_apply, Pi.single_apply]
  obtain ⟨lipRadius, hlipRadius, hlipOuter, principalLip, _zeroLip, hprincipalLip, _hzeroLip⟩ :=
    exists_reflected_fields_lipschitz 0 0 (by simp) outerRadius houter
      (fun point => Elliptic.matrixCLM (originalMatrix point)) (fun _ => 0)
      hmatrixC1 contDiffWithinAt_const
      (by
        intro row column hparity point hp hz
        rw [hentry]
        exact hmixed row column hparity point hp hz)
      (by intro point hp hz; rfl)
  have hentries : (fun point row column =>
      Elliptic.matrixCLM (originalMatrix point) (spatialDirection column) row) = originalMatrix := by
    funext point row column
    exact hentry point row column
  rw [hentries] at hprincipalLip
  have hreflectedLip : LipschitzOnWith principalLip
      (ViscousJangReflection.reflectedCoefficient 0 (fun point => Elliptic.matrixCLM (originalMatrix point)))
      (closedBall (0 : SpatialPoint) lipRadius) := by
    rw [funext (ViscousJangReflection.reflectedCoefficient_eq_matrix 0 originalMatrix)]
    exact hprincipalLip
  let radius := min (outerRadius / 8) (lipRadius / 4)
  have hradius : 0 < radius := lt_min (by positivity) (by positivity)
  have hradiusOuter : radius ≤ outerRadius / 8 := min_le_left _ _
  have hradiusLip : radius ≤ lipRadius / 4 := min_le_right _ _
  have htwice : 2 * radius ≤ outerRadius := by linarith
  have htwiceStrict : 2 * radius < outerRadius := by linarith
  have htwiceLip : 2 * radius ≤ lipRadius := by linarith
  have hinnerCompact : openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius) ⊆ compact := by
    rintro point ⟨hp, hn⟩
    exact ⟨closedBall_subset_closedBall htwice (ball_subset_closedBall hp), show 0 ≤ point 0 from (show 0 < point 0 from hn).le⟩
  have hinnerDomain : MapsTo chart.chart.symm
      (openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius)) domain := by
    intro point hp
    exact hinside point ⟨ball_subset_ball htwice hp.1, hp.2⟩
  have hsourceCoordinate : ContinuousOn (source ∘ chart.chart.symm)
      (openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius)) :=
    hsource.comp (chart.chart.continuousOn_symm.mono
      (fun _ hp => htarget (hinnerCompact hp).1)) hinnerDomain
  let weightedSourceBound := max 0 densityBound * sourceBound
  have hweightedSourceBound : 0 ≤ weightedSourceBound :=
    mul_nonneg (le_max_left _ _) hsourceBound
  have hweightedSource (point : SpatialPoint)
      (hp : point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius)) :
      |chart.weightedSource data source point| ≤ weightedSourceBound := by
    have hmass : |chart.volumeDensity data point| ≤ max 0 densityBound := by
      simpa only [Real.norm_eq_abs] using
        (hdensityBound point (hinnerCompact hp)).trans (le_max_right _ _)
    change |chart.volumeDensity data point * source (chart.chart.symm point)| ≤ _
    rw [abs_mul]
    exact mul_le_mul hmass (hsourceNorm _ (hinnerDomain hp)) (abs_nonneg _) (le_max_left _ _)
  obtain ⟨representative, hC1, hvalue, hzero, hholder⟩ :=
    exists_C1_coordinate_representative_of_upper_weighted_sphere_equation data hopen hcompact
      chart hinterior coefficient outerRadius radius hradius htwiceStrict htarget hinnerDomain
      cutoff hcutoff hsupport hcutoffSource
      (fun point hp => hone point (closedBall_subset_closedBall (by linarith)
        (ball_subset_closedBall hp)))
      localGraph hgenerators hdirichlet hmatrix ellipticity matrixBound hellipticity hmatrixBound
      (fun point hp hn => (hbounds point ⟨closedBall_subset_closedBall htwice hp, hn⟩).1)
      (fun point hp hn => (hbounds point ⟨closedBall_subset_closedBall htwice hp, hn⟩).2.1)
      (by
        intro point hp row column
        simpa only [star_trivial] using (hpositive point (hinnerCompact hp)).isHermitian.apply column row)
      principalLip (hreflectedLip.mono (closedBall_subset_closedBall htwiceLip))
      source (hsourceCoordinate.aestronglyMeasurable
        (isOpen_openUpperHalfBall 0 0 (2 * radius)).measurableSet)
      weightedSourceBound hweightedSourceBound
      (by
        filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall 0 0 (2 * radius)).measurableSet] with point hp
        exact hweightedSource point hp)
      drift hdrift hcoordinateDrift hdriftC1 driftBound hdriftBound
      (fun point hp => (hbounds point (hinnerCompact hp)).2.2.1)
      boundaryLoad value hequation
  exact ⟨radius / 4, by positivity, by linarith, representative, hC1, hvalue, hzero, hholder⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
