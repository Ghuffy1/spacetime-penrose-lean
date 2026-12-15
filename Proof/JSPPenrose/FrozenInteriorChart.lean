import JSPPenrose.FrozenChartRepresentative
import JSPPenrose.WeightedWithinDriftRegularity
import JSPPenrose.CompactUpperCoefficientBounds
import JSPPenrose.MeasurableWeightedCoordinateEquation
import JSPPenrose.IntrinsicH1CoordinatePartials
import JSPPenrose.BoundedUpperWeightedSphereC1

/-! An interior chart with a C¹,α version of the actual frozen solution. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Matrix.Norms.Elementwise BigOperators ContDiff ENNReal Manifold RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance interiorWeakC1MeasurableSpace : MeasurableSpace M := borel M
local instance interiorWeakC1BorelSpace : BorelSpace M := ⟨rfl⟩


theorem frozen_interior_chart_of_regular_fields
    (data : SmoothInitialData M) {domain D : Set M} (he : domain = interior D)
    (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (htensor : ContMDiffOn (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 1
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        point (coefficient.tensor point)) domain)
    (hweight : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 coefficient.weight domain)
    (hsymmetric : ∀ point first second, coefficient.tensor point first second =
      coefficient.tensor point second first)
    (hpositive : ∀ point (v : SpatialTangent point), v ≠ 0 → 0 < coefficient.tensor point v v)
    (hweightPositive : ∀ point, 0 < coefficient.weight point)
    (source : M → ℝ) (hsource : ContinuousOn source domain)
    (drift : SpatialVectorField M)
    (hdrift : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun point => TotalSpace.mk' SpatialPoint point (drift point)) domain)
    (load : M → ℝ) (value : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact value test =
        -(∫ point in domain, source point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (drift point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
          load point ∂data.surfaceAreaMeasure)) :
    FrozenChartRepresentative data D (IntrinsicH1.valueMap data hcompact value) center := by
  classical
  let chart := interiorSmoothCoordinateChart center
  have hcenterSource : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    interiorEuclideanChart_source_subset_interior center
  obtain ⟨outerRadius, houterRadius, htarget, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, outerGraph, hweak, _hpullback,
      hvalue, _hweakGradient, _graphBound, _hgraphBound, _hgraphEstimate, hpartial⟩ :=
    IntrinsicH1.exists_interior_local_coordinate_map_with_generator_partials data hcompact center hinterior
  have hinverseDomain : chart.chart.symm ⁻¹' domain ∈ 𝓝 (chart.chart center) :=
    (chart.chart.tendsto_symm hcenterSource) (hopen.mem_nhds hcenter)
  obtain ⟨domainRadius, hdomainRadius, hdomainBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hinverseDomain
  let radius := min (outerRadius / 4) (min (domainRadius / 4) (1 / 32))
  have hradius : 0 < radius := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hradiusOuter : radius ≤ outerRadius / 4 := min_le_left _ _
  have hradiusDomain : radius ≤ domainRadius / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hradiusUnit : radius ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  let base := chart.chart center
  let compact := closedBall base radius
  let region := ball base radius
  let outer := ball base outerRadius
  have hcompactTarget : compact ⊆ chart.chart.target :=
    (closedBall_subset_closedBall (by linarith : radius ≤ outerRadius)).trans htarget
  have hinside (point : SpatialPoint) (hp : point ∈ compact) : chart.chart.symm point ∈ domain :=
    hdomainBall (closedBall_subset_closedBall (by linarith : radius ≤ domainRadius) hp)
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have houter : MeasurableSet outer := isOpen_ball.measurableSet
  have hsubset : region ⊆ outer := ball_subset_ball (by linarith)
  have hparameter : ContinuousOn chart.chart.symm compact := chart.chart.continuousOn_symm.mono hcompactTarget
  have hmatrixC1 : ContDiffOn ℝ 1 (chart.weightedPrincipal data coefficient.tensor coefficient.weight) compact := by
    intro point hp
    exact chart.weightedPrincipal_contDiffWithinAt_of_inverse_mapsTo data (by norm_num)
      domain compact coefficient.tensor coefficient.weight (hcompactTarget hp) hinside
      (htensor _ (hinside point hp)) (hweight _ (hinside point hp))
  have hdriftC1 (x : SpatialPoint) (hx : x ∈ compact) : ContDiffAt ℝ 1 (chart.weightedDrift data drift) x := by
    let E := chart.chart.symm ⁻¹' domain
    have inside : E ∈ 𝓝 x := (chart.chart.symm.continuousAt (hcompactTarget hx)).preimage_mem_nhds
      (hopen.mem_nhds (hinside x hx))
    exact (chart.weightedDrift_contDiffWithinAt_of_inverse_mapsTo data (by norm_num)
      domain E drift (fun _ h => h) (hcompactTarget hx) (hdrift _ (hinside x hx))).contDiffAt inside
  have hsourceCoordinate : ContinuousOn (chart.weightedSource data source) compact :=
    (chart.volumeDensity_continuousOn data |>.mono hcompactTarget).mul
      (hsource.comp hparameter hinside)
  let localGraph := (localGraphRestriction houter region).comp outerGraph
  have hlocalWeak : localGraph value ∈ W12 region :=
    localGraphRestriction_mem_W12 houter hregion hsubset _ (hweak value)
  have hlocalPartial (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex) :
      (localGraph generator direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm) :=
    (localGraphRestriction_ae houter hregion hsubset (outerGraph generator) direction.succ).trans
      (ae_restrict_of_ae_restrict_of_subset hsubset (hpartial generator direction))
  have hdriftAt : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point := by
    intro point hp
    exact ((hdrift point hp).contMDiffAt (hopen.mem_nhds hp)).of_le (by norm_num)
  have hsourceMeasurable : AEStronglyMeasurable (source ∘ chart.chart.symm) (volume.restrict region) :=
    ((hsource.comp hparameter hinside).mono ball_subset_closedBall).aestronglyMeasurable hregion
  let matrix := chart.weightedPrincipal data coefficient.tensor coefficient.weight
  let op := fun p => Elliptic.matrixCLM (matrix p)
  have pos (point : SpatialPoint) (hp : point ∈ compact) : (matrix point).PosDef :=
    chart.weightedPrincipal_posDef data coefficient.tensor coefficient.weight
      hsymmetric hpositive hweightPositive (hcompactTarget hp)
  let matrixMap : CovariantTensor →L[ℝ] (SpatialPoint →L[ℝ] SpatialPoint) :=
    ⟨(Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap,
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional⟩
  have hcompact' : IsCompact compact := isCompact_closedBall _ _
  have hcont : ContDiffOn ℝ 1 op compact := matrixMap.contDiff.comp_contDiffOn hmatrixC1
  obtain ⟨θ,hθ,bounds⟩ := Elliptic.exists_uniformlyElliptic_on_compact op compact hcompact'
    ⟨base,mem_closedBall_self hradius.le⟩ hcont.continuousOn
    (fun p hp => Matrix.isSymmetric_toEuclideanLin_iff.mpr (pos p hp).isHermitian) (by
      intro p hp v hv
      rw [real_inner_comm]
      change inner ℝ v (Elliptic.matrixCLM (matrix p) v) > 0
      rw [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
      apply (pos p hp).dotProduct_mulVec_pos
      intro zero
      apply hv
      ext i
      exact congrFun zero i)
  let A := compact.piecewise op (fun _ => 0)
  have meas : Measurable A := hcont.continuousOn.measurable_piecewise continuousOn_const
    hcompact'.isClosed.measurableSet
  have agree : EqOn A op compact := fun _ hp => piecewise_eq_of_mem compact _ _ hp
  have hA : ContDiffOn ℝ 1 A compact := hcont.congr agree
  have hcoercive (x : SpatialPoint) (hx : x ∈ compact) (v : SpatialPoint) :
      θ * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v := by
    rw [agree hx]; exact bounds.coercive x hx v
  obtain ⟨w,hw,hae,_,hh⟩ := frozen_inner_C1_holder base radius hradius A meas hA θ hθ hcoercive
    (localGraph value) hlocalWeak (chart.weightedSource data source) hsourceCoordinate
    (chart.weightedDrift data drift) hdriftC1 (by
      intro test ht
      have hraw := chart.measurable_weighted_drift_coordinate_equation data hopen hcompact hchartInterior
        coefficient region compact hregion hcompact' ball_subset_closedBall hcompactTarget hmatrixC1.continuousOn
        localGraph hlocalPartial source hsourceMeasurable drift hdriftAt load value hequation test ht
        (by rintro _ ⟨p,hp,rfl⟩; exact hinside p (ball_subset_closedBall (ht.tsupport_subset hp)))
      have hop : AEStronglyMeasurable op (volume.restrict region) :=
        (hcont.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable hregion
      obtain ⟨Q,hQ⟩ := hcompact'.exists_bound_of_continuousOn hcont.continuousOn
      have pair := matrix_gradient_pairing_integral region (localGraph value) matrix
        ((ae_restrict_mem hregion).mono (fun p hp i j => by
          simp only [matrix, SmoothCoordinateChart.weightedPrincipal, hsymmetric _ (chart.coordinateCovectorGradient data i _)
            (chart.coordinateCovectorGradient data j _)]))
        hop Q ((ae_restrict_mem hregion).mono (fun p hp => hQ p (ball_subset_closedBall hp))) test ht
      rw [pair] at hraw
      refine Eq.trans ?_ hraw
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hregion] with p hp
      simp only [agree (ball_subset_closedBall hp),op])
  let V := ball base (radius / 8)
  have small : V ⊆ region := ball_subset_ball (by linarith)
  have hsmall : V ⊆ outer := small.trans hsubset
  have mV : MeasurableSet V := isOpen_ball.measurableSet
  have ae : w =ᵐ[volume.restrict V] (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    filter_upwards [hae,ae_restrict_of_ae_restrict_of_subset small
      (localGraphRestriction_ae houter hregion hsubset (outerGraph value) 0),
      ae_restrict_of_ae_restrict_of_subset hsmall (hvalue value)] with p a h k
    exact a.trans (h.trans k)
  let U := chart.representativeNeighborhood V
  have inU : U ⊆ domain := by
    intro p hp
    have h := hinside (chart.chart p) (ball_subset_closedBall (small hp.2))
    rwa [chart.chart.left_inv hp.1] at h
  refine ⟨chart,base,radius / 8,by positivity,⟨hcenterSource,show base ∈ ball base (radius / 8) from mem_ball_self (by positivity)⟩,
    w,hw,?_,?_,hh⟩
  · have result := chart.representative_ae_on_intrinsic_neighborhood data hchartInterior
      (region := V) isOpen_ball (IntrinsicH1.valueMap data hcompact value) w ae
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left result
  · intro p hp
    have outside := hp.2
    rw [← he,hopen.frontier_eq] at outside
    exact (outside.2 (inU hp.1)).elim

end
end JSPPenrose.ManifoldMixedGraph
