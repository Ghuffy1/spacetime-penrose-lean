module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.OddC1WeakRepresentative
public import JSPPenrose.MeasurableWeightedCoordinateEquation
public import JSPPenrose.MatrixGradientFlux
public import JSPPenrose.ArtificialSphereInnerGraph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The original weighted equation gives a C1 artificial-boundary value
when its upper drift is C1 and its reflected principal is Lipschitz. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section
open scoped NNReal
set_option maxHeartbeats 1400000

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance upperWeightedSphereC1MeasurableSpace : MeasurableSpace M := borel M
local instance upperWeightedSphereC1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_C1_coordinate_representative_of_upper_weighted_sphere_equation
    (data : SmoothInitialData M) {domain : Set M}
    (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (outerRadius radius : ℝ) (hradius : 0 < radius)
    (hradii : 2 * radius < outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (hinside : ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius),
      chart.chart.symm point ∈ domain)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hcutoffSource : tsupport cutoff ⊆ chart.chart.source)
    (hone : ∀ point ∈ ball (0 : SpatialPoint) (2 * radius), cutoff (chart.chart.symm point) = 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1 (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hcutoffSource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (hdirichlet : ∀ function, localGraph function ∈
      H01 (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hmatrixContinuous : ContinuousOn (chart.weightedPrincipal data coefficient.tensor coefficient.weight)
      (closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0))
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hnorm : ∀ point ∈ closedBall (0 : SpatialPoint) (2 * radius), 0 ≤ point 0 →
      ‖Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point)‖ ≤ matrixBound)
    (helliptic : ∀ point ∈ closedBall (0 : SpatialPoint) (2 * radius), 0 ≤ point 0 →
      ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ
        (Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point) vector) vector)
    (hsymmetric : ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius), ∀ row column,
      chart.weightedPrincipal data coefficient.tensor coefficient.weight point row column =
        chart.weightedPrincipal data coefficient.tensor coefficient.weight point column row)
    (principalLip : ℝ≥0)
    (hprincipalLip : LipschitzOnWith principalLip
      (ViscousJangReflection.reflectedCoefficient 0 (fun point =>
        Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point)))
      (closedBall (0 : SpatialPoint) (2 * radius)))
    (source : M → ℝ)
    (hsource : AEStronglyMeasurable (source ∘ chart.chart.symm)
      (volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius))))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hsourceNorm : ∀ᵐ point ∂volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius)),
      |chart.weightedSource data source point| ≤ sourceBound)
    (drift : SpatialVectorField M)
    (hdrift : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point)
    (hdriftContinuous : ContinuousOn (chart.weightedDrift data drift)
      (closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0))
    (hdriftC1 : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 (chart.weightedDrift data drift) (closedUpperHalfSpace 0) point)
    (driftBound : ℝ) (hdriftBound : 0 ≤ driftBound)
    (hdriftNorm : ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius),
      ‖chart.weightedDrift data drift point‖ ≤ driftBound)
    (boundaryLoad : M → ℝ) (value : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact value test =
        -(∫ point in domain, source point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (drift point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
          boundaryLoad point ∂data.surfaceAreaMeasure)) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball (0 : SpatialPoint) (radius / 4)) ∧
      (representative =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (radius / 4))]
        (localGraph value 0 : SpatialPoint → ℝ)) ∧
      (∀ point ∈ ball (0 : SpatialPoint) (radius / 4), point 0 = 0 → representative point = 0) ∧
      ∀ row, ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
        ∀ first ∈ ball (0 : SpatialPoint) (radius / 4),
        ∀ last ∈ ball (0 : SpatialPoint) (radius / 4),
          |partialD row representative last - partialD row representative first| ≤
            constant * dist last first ^ exponent := by
  classical
  let innerRegion := openUpperHalfBall 0 (0 : SpatialPoint) (2 * radius)
  let outer := openUpperHalfBall 0 (0 : SpatialPoint) outerRadius
  have hinner : MeasurableSet innerRegion := (isOpen_openUpperHalfBall 0 0 (2 * radius)).measurableSet
  have houter : MeasurableSet outer := (isOpen_openUpperHalfBall 0 0 outerRadius).measurableSet
  have hsubset : innerRegion ⊆ outer := inter_subset_inter_left _ (ball_subset_ball hradii.le)
  let compact := closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0
  have hcompactCoordinates : IsCompact compact :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hcompactTarget : compact ⊆ chart.chart.target := fun _ hp => htarget hp.1
  have hcompactSubset : innerRegion ⊆ compact := by
    intro point hp
    exact ⟨closedBall_subset_closedBall hradii.le (ball_subset_closedBall hp.1), (show 0 < point 0 from hp.2).le⟩
  let innerGraph := (restrictGraph outer innerRegion houter).comp localGraph
  have hpartial (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex) :
      (innerGraph generator direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
        partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm) :=
    (restrictGraph_ae houter hinner hsubset (localGraph generator) direction.succ).trans
      (generator_partials_on_inner_halfBall data hcompact chart outerRadius (2 * radius) hradii.le htarget
        cutoff hcutoff hsupport hcutoffSource hone localGraph hgenerators generator direction)
  have hcoordinate := chart.measurable_weighted_drift_coordinate_equation data hopen hcompact
    hinterior coefficient innerRegion compact hinner hcompactCoordinates
    hcompactSubset hcompactTarget hmatrixContinuous innerGraph hpartial source hsource drift hdrift
    boundaryLoad value hequation
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hmatrixContinuous' : ContinuousOn (fun point =>
      Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point))
      compact :=
    hlinear.comp_continuousOn hmatrixContinuous
  have hmatrixAESM := (hmatrixContinuous'.mono hcompactSubset).aestronglyMeasurable (μ := volume) hinner
  have hmatrixNorm : ∀ᵐ point ∂volume.restrict innerRegion,
      ‖Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point)‖ ≤ matrixBound := by
    filter_upwards [ae_restrict_mem hinner] with point hp
    exact hnorm point (ball_subset_closedBall hp.1) (show 0 < point 0 from hp.2).le
  have hmatrixSymmetric : ∀ᵐ point ∂volume.restrict innerRegion, ∀ row column,
      chart.weightedPrincipal data coefficient.tensor coefficient.weight point row column =
        chart.weightedPrincipal data coefficient.tensor coefficient.weight point column row := by
    filter_upwards [ae_restrict_mem hinner] with point hp
    exact hsymmetric point hp
  letI : IsFiniteMeasure (volume.restrict (ball (0 : SpatialPoint) (2 * radius))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  letI : IsFiniteMeasure (volume.restrict innerRegion) :=
    isFiniteMeasure_of_le (volume.restrict (ball (0 : SpatialPoint) (2 * radius)))
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hdriftMem : MemLp (chart.weightedDrift data drift) 2 (volume.restrict innerRegion) :=
    MemLp.of_bound ((hdriftContinuous.mono hcompactSubset).aestronglyMeasurable hinner) driftBound
      (by filter_upwards [ae_restrict_mem hinner] with point hp; exact hdriftNorm point hp)
  obtain ⟨flux, hflux, hvectorEquation⟩ := matrix_coordinate_equation_has_vector_flux innerRegion
    (innerGraph value) (chart.weightedPrincipal data coefficient.tensor coefficient.weight)
    (chart.weightedDrift data drift) hmatrixAESM matrixBound hmatrixNorm hmatrixSymmetric hdriftMem
    (chart.weightedSource data source) (by
      intro test htest
      apply hcoordinate test htest
      rintro _ ⟨point, hp, rfl⟩
      exact hinside point (htest.tsupport_subset hp))
  have hdensity : ContinuousOn (chart.volumeDensity data) innerRegion := by
    intro point hp
    exact (chart.volumeDensity_contDiffAt data (hcompactTarget (hcompactSubset hp))).continuousAt.continuousWithinAt
  have hforcingMem : MemLp (fun point => -chart.weightedSource data source point) 2
      (volume.restrict innerRegion) :=
    MemLp.of_bound (((hdensity.aestronglyMeasurable hinner).mul hsource).neg) sourceBound
      (by simpa only [Real.norm_eq_abs, abs_neg] using hsourceNorm)
  let forcing := hforcingMem.toLp (fun point => -chart.weightedSource data source point)
  have hgradient : vectorOfClasses (fun row => innerGraph value row.succ)
      =ᵐ[volume.restrict innerRegion] vectorOfClasses (fun row => localGraph value row.succ) := by
    filter_upwards [vectorOfClasses_ae (fun row => innerGraph value row.succ),
      ae_restrict_of_ae_restrict_of_subset hsubset (vectorOfClasses_ae (fun row => localGraph value row.succ)),
      ae_all_iff.mpr (fun (row : SpatialIndex) => restrictGraph_ae houter hinner hsubset (localGraph value) row.succ)]
      with point hsmall hlarge heq
    rw [hsmall, hlarge]
    ext row
    exact heq row
  have hrawEquation (test : SpatialPoint → ℝ) (htest : IsTestFn innerRegion test) :
      (∫ point in innerRegion,
        inner ℝ (Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point)
          (vectorOfClasses (fun row => localGraph value row.succ) point) + chart.weightedDrift data drift point)
          (gradient test point)) = ∫ point in innerRegion, forcing point * test point := by
    calc
      _ = ∫ point in innerRegion, inner ℝ (flux point) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hflux, hgradient] with point hf hg
        rw [hf, hg]
      _ = -(∫ point in innerRegion, chart.weightedSource data source point * test point) :=
        hvectorEquation test htest
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [hforcingMem.coeFn_toLp] with point hp
        rw [hp]
        ring
  let extendedMatrix := compact.piecewise
    (fun point => Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight point))
    (fun _ => (1 : SpatialPoint →L[ℝ] SpatialPoint))
  let extendedDrift := compact.piecewise (chart.weightedDrift data drift) (fun _ => 0)
  have hmatrixMeasurable : Measurable extendedMatrix :=
    hmatrixContinuous'.measurable_piecewise continuousOn_const hcompactCoordinates.isClosed.measurableSet
  have hdriftMeasurable : Measurable extendedDrift :=
    hdriftContinuous.measurable_piecewise continuousOn_const hcompactCoordinates.isClosed.measurableSet
  have hsmallCompact {point : SpatialPoint}
      (hp : point ∈ closedBall (0 : SpatialPoint) (2 * radius)) (hnormal : 0 ≤ point 0) :
      point ∈ compact := ⟨closedBall_subset_closedBall hradii.le hp, hnormal⟩
  have hextendedEquation (test : SpatialPoint → ℝ) (htest : IsTestFn innerRegion test) :
      (∫ point in innerRegion, inner ℝ
        (extendedMatrix point (vectorOfClasses (fun row => localGraph value row.succ) point) +
          extendedDrift point) (gradient test point)) =
        ∫ point in innerRegion, forcing point * test point := by
    apply (integral_congr_ae ?_).trans (hrawEquation test htest)
    filter_upwards [ae_restrict_mem hinner] with point hp
    simp only [extendedMatrix, extendedDrift, piecewise_eq_of_mem compact _ _ (hcompactSubset hp)]
  have hextendedPrincipal (point : SpatialPoint)
      (hp : point ∈ closedBall (0 : SpatialPoint) (2 * radius)) :
      ViscousJangReflection.reflectedCoefficient 0 extendedMatrix point =
        ViscousJangReflection.reflectedCoefficient 0 (fun other =>
          Elliptic.matrixCLM (chart.weightedPrincipal data coefficient.tensor coefficient.weight other)) point := by
    by_cases hn : 0 ≤ point 0
    · simp only [ViscousJangReflection.reflectedCoefficient, if_pos hn, extendedMatrix,
        piecewise_eq_of_mem compact _ _ (hsmallCompact hp hn)]
    · have hreflect : reflection 0 point ∈ closedBall (0 : SpatialPoint) (2 * radius) := by
        simpa only [mem_closedBall, dist_zero_right, (reflection 0).norm_map] using hp
      have hpositive : 0 ≤ reflection 0 point 0 := by
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr (le_of_not_ge hn)
      simp only [ViscousJangReflection.reflectedCoefficient, if_neg hn, extendedMatrix,
        piecewise_eq_of_mem compact _ _ (hsmallCompact hreflect hpositive)]
  have hextendedLip : LipschitzOnWith principalLip
      (ViscousJangReflection.reflectedCoefficient 0 extendedMatrix)
      (closedBall (0 : SpatialPoint) (2 * radius)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro first hf last hl
    rw [hextendedPrincipal first hf, hextendedPrincipal last hl]
    exact hprincipalLip.dist_le_mul first hf last hl
  have hextendedDriftC1 (point : SpatialPoint)
      (hp : point ∈ closedBall (0 : SpatialPoint) (2 * radius) ∩ closedUpperHalfSpace 0) :
      ContDiffWithinAt ℝ 1 extendedDrift (closedUpperHalfSpace 0) point := by
    apply (hdriftC1 point (hsmallCompact hp.1 hp.2)).congr_of_eventuallyEq
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (closedBall_subset_ball hradii hp.1)),
      self_mem_nhdsWithin] with other hball hhalf
    exact piecewise_eq_of_mem compact _ _ ⟨ball_subset_closedBall hball, hhalf⟩
    exact piecewise_eq_of_mem compact _ _ (hsmallCompact hp.1 hp.2)
  obtain ⟨representative, hC1, hvalue, _hderivative, hzero, _hholder⟩ :=
    exists_C1_odd_representative_of_c1_upper_equation 0 outerRadius (2 * radius) (by positivity) hradii.le
      extendedMatrix hmatrixMeasurable ellipticity matrixBound hellipticity hmatrixBound
      (by
        intro point hp hn
        simpa only [extendedMatrix, piecewise_eq_of_mem compact _ _ (hsmallCompact hp hn)] using
          hnorm point hp hn)
      (by
        intro point hp hn
        simpa only [extendedMatrix, piecewise_eq_of_mem compact _ _ (hsmallCompact hp hn)] using
          helliptic point hp hn)
      principalLip hextendedLip
      extendedDrift hdriftMeasurable driftBound hdriftBound
      (by
        intro point hp
        simpa only [extendedDrift, piecewise_eq_of_mem compact _ _ (hcompactSubset hp)] using
          hdriftNorm point hp)
      hextendedDriftC1 (localGraph value) (hdirichlet value) forcing sourceBound hsourceBound
      (by
        filter_upwards [hforcingMem.coeFn_toLp, hsourceNorm] with point hp hb
        simpa only [forcing, hp, abs_neg] using hb)
      hextendedEquation
  have hquotient : 2 * radius / 8 = radius / 4 := by ring
  refine ⟨representative, ?_, ?_, ?_, ?_⟩
  · simpa only [hquotient] using hC1
  · simpa only [hquotient, openUpperHalfBall] using hvalue
  · simpa only [hquotient] using hzero
  · simpa only [hquotient] using _hholder

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
