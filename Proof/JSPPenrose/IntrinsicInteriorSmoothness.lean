module

public import JSPPenrose.IntrinsicInteriorC2
public import JSPPenrose.LocalSemilinearInteriorSmoothness

/-!
The C2 representative of the completed intrinsic graph is smooth on
interior subballs. Its classical gradient replaces the graph gradient
in the actual density-weighted source by a.e. equality.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal
  RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicInteriorSmoothMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicInteriorSmoothBorelSpace : BorelSpace M := ⟨rfl⟩

theorem contDiffOn_infty_of_C2_coordinate_graph_representative
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (base : SpatialPoint) {radius representativeRadius innerRadius : ℝ}
    (hinner : 0 < innerRadius) (hrepresentative : innerRadius < representativeRadius)
    (hradii : representativeRadius < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hnonzero : ∀ point ∈ closedBall base radius, regularizer (chart.chart.symm point) ≠ 0)
    (graph : H1amb (ball base radius))
    (hweak : LocalWeakSol (ball base radius) (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0) (coordinateSource chart data graph drift regularizer forcing lift)
      (graph 0) (fun direction => graph direction.succ))
    (representative : SpatialPoint → ℝ)
    (hC2 : ContDiffOn ℝ 2 representative (ball base representativeRadius))
    (hvalue : representative =ᵐ[volume.restrict (ball base representativeRadius)] graph 0)
    (hgradient : ∀ direction, partialD direction representative
      =ᵐ[volume.restrict (ball base representativeRadius)] graph direction.succ) :
    ContDiffOn ℝ ∞ representative (ball base innerRadius) := by
  let metric := chart.metricInCoordinates data
  let inverse : TensorField := fun point => (metric point)⁻¹
  let principal := weightedInverseMetric metric
  let weight := fun point => chart.volumeDensity data point * drift (chart.chart.symm point)
  let reg := regularizer ∘ chart.chart.symm
  let force := fun point => chart.volumeDensity data point * forcing (chart.chart.symm point)
  let scalarLift := lift ∘ chart.chart.symm
  let shift := gradient scalarLift
  let actualSource := fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (inverse point))
    (WithLp.toLp 2 (fun direction => partialD direction representative point) + shift point)
    (reg point) + force point
  have hsmall : ball base representativeRadius ⊆ ball base radius := ball_subset_ball hradii.le
  have htargetSmall : ball base representativeRadius ⊆ chart.chart.target :=
    hsmall.trans (ball_subset_closedBall.trans htarget)
  have hmetric (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ metric point := chart.metricInCoordinates_contDiffAt data (htargetSmall hp)
  have hmetricPositive (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      (metric point).PosDef := chart.metricInCoordinates_posDef data (htargetSmall hp)
  have hinverse (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ inverse point :=
    contDiffAt_tensor_inverse (hmetric point hp) (hmetricPositive point hp).det_pos.ne'
  have hprincipalSmooth (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ principal point := weightedInverseMetric_contDiffAt (hmetric point hp)
        (hmetricPositive point hp).det_pos
  have hdensity (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ (chart.volumeDensity data) point := chart.volumeDensity_contDiffAt data (htargetSmall hp)
  have hweight (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ weight point :=
    (hdensity point hp).mul (chart.scalar_contDiffAt drift hdrift (htargetSmall hp))
  have hreg (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ reg point := chart.scalar_contDiffAt regularizer hregularizer (htargetSmall hp)
  have hforce (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ force point :=
    (hdensity point hp).mul (chart.scalar_contDiffAt forcing hforcing (htargetSmall hp))
  have hshift (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      ContDiffAt ℝ ∞ shift point := by
    have hliftAt : ContDiffAt ℝ ∞ scalarLift point := chart.scalar_contDiffAt lift hlift (htargetSmall hp)
    change ContDiffAt ℝ ∞
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalarLift other)) point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point (hliftAt.fderiv_right (by simp))
  have hmatrix (point : SpatialPoint) : Elliptic.matrixCLM (principal point) =
      chart.volumeDensity data point • coordinatePrincipal metric point := by
    simp only [principal, weightedInverseMetric, coordinatePrincipal, SmoothCoordinateChart.volumeDensity,
      Elliptic.matrixCLM, map_smul, metric]
  have hprincipalSymmetric (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) :
      (Elliptic.matrixCLM (principal point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
    rw [hmatrix]
    change (chart.volumeDensity data point •
      (coordinatePrincipal metric point : SpatialPoint →ₗ[ℝ] SpatialPoint)).IsSymmetric
    exact LinearMap.IsSymmetric.smul (by simp) (coordinatePrincipal_symmetric (hmetricPositive point hp))
  have hprincipalPositive (point : SpatialPoint) (hp : point ∈ ball base representativeRadius)
      (vector : SpatialPoint) (hvector : vector ≠ 0) :
      0 < ⟪Elliptic.matrixCLM (principal point) vector, vector⟫ := by
    rw [hmatrix]
    simp only [smul_apply, real_inner_smul_left]
    exact mul_pos (chart.volumeDensity_pos data (htargetSmall hp))
      (coordinatePrincipal_positive (hmetricPositive point hp) vector hvector)
  have hpositive (point : SpatialPoint) (hp : point ∈ ball base representativeRadius) (vector : SpatialPoint) :
      0 ≤ ⟪Elliptic.matrixCLM (inverse point) vector, vector⟫ := by
    by_cases hzero : vector = 0
    · simp [hzero]
    · exact (coordinatePrincipal_positive (hmetricPositive point hp) vector hzero).le
  have hsourceRep : coordinateSource chart data graph drift regularizer forcing lift
      =ᵐ[volume.restrict (ball base representativeRadius)] actualSource := by
    filter_upwards [Filter.eventually_all.mpr hgradient,
      ae_restrict_of_ae_restrict_of_subset hsmall (coordinateGradientMap_ae (ball base radius) graph)]
      with point hg hmap
    have hvector : (WithLp.toLp 2 (fun direction => graph direction.succ point) : SpatialPoint) =
        WithLp.toLp 2 (fun direction => partialD direction representative point) := by
      apply PiLp.ext
      intro direction
      exact (hg direction).symm
    change chart.volumeDensity data point *
      (drift (chart.chart.symm point) * RegularizedNorm.metricValue (coordinatePrincipal metric point)
        (coordinateGradientMap (ball base radius) graph point + gradient scalarLift point)
        (reg point) + forcing (chart.chart.symm point)) = actualSource point
    rw [hmap, hvector]
    dsimp only [actualSource, weight, force, shift, inverse, coordinatePrincipal]
    ring
  have hrestricted : LocalWeakSol (ball base representativeRadius) principal (fun _ _ => 0) (fun _ => 0)
      (coordinateSource chart data graph drift regularizer forcing lift)
      (graph 0) (fun direction => graph direction.succ) := by
    intro test htest hsupport htargetTest
    have hplain (value : SpatialPoint → ℝ) :
        (∫ point in ball base representativeRadius, value point * test point) =
          ∫ point in ball base radius, value point * test point :=
      WeakComparison.setIntegral_eq_on_larger_domain hsmall _ (fun point hp => by
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (htargetTest hs)), mul_zero])
    have hpartial (value : SpatialPoint → ℝ) (direction : SpatialIndex) :
        (∫ point in ball base representativeRadius, value point * partialD direction test point) =
          ∫ point in ball base radius, value point * partialD direction test point :=
      WeakComparison.setIntegral_eq_on_larger_domain hsmall _ (fun point hp => by
        rw [show partialD direction test point = 0 from image_eq_zero_of_notMem_tsupport
          (fun hs => hp (htargetTest (tsupport_partialD_subset direction test hs))), mul_zero])
    simp_rw [hplain, hpartial]
    exact hweak test htest hsupport (htargetTest.trans hsmall)
  have hrepresentativeWeak : LocalWeakSol (ball base representativeRadius) principal
      (fun _ _ => 0) (fun _ => 0) actualSource representative (fun direction => partialD direction representative) := by
    intro test htest hsupport htargetTest
    have hsourceIntegral : (∫ point in ball base representativeRadius,
        actualSource point * test point) = ∫ point in ball base representativeRadius,
          coordinateSource chart data graph drift regularizer forcing lift point * test point := by
      apply integral_congr_ae
      filter_upwards [hsourceRep] with point hp
      rw [hp]
    have hprincipalIntegral (row column : SpatialIndex) :
        (∫ point in ball base representativeRadius,
          principal point row column * partialD row representative point * partialD column test point) =
        ∫ point in ball base representativeRadius,
          principal point row column * graph row.succ point * partialD column test point := by
      apply integral_congr_ae
      filter_upwards [hgradient row] with point hp
      rw [hp]
    simpa only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero,
      hprincipalIntegral, hsourceIntegral] using hrestricted test htest hsupport htargetTest
  exact InteriorSobolevAlgebra.contDiffOn_infty_of_local_C2_regularized_solution
    principal inverse weight reg force representative shift base hinner hrepresentative
    hprincipalSmooth hprincipalSymmetric hprincipalPositive hinverse hweight hreg hforce hshift hC2 hpositive
    (fun point hp => hnonzero point (ball_subset_closedBall (hsmall hp))) hrepresentativeWeak

theorem exists_smooth_representative_for_coordinate_graph
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (base : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hnonzero : ∀ point ∈ closedBall base radius, regularizer (chart.chart.symm point) ≠ 0)
    (graph : H1amb (ball base radius)) (hgraph : graph ∈ W12 (ball base radius))
    (hsource : MemLp (coordinateSource chart data graph drift regularizer forcing lift)
      2 (volume.restrict (ball base radius)))
    (hweak : LocalWeakSol (ball base radius) (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0)
      (coordinateSource chart data graph drift regularizer forcing lift)
      (graph 0) (fun direction => graph direction.succ)) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ ∞ representative (ball base (radius / 256)) ∧
      representative =ᵐ[volume.restrict (ball base (radius / 256))] graph 0 ∧
      ∀ direction, partialD direction representative
        =ᵐ[volume.restrict (ball base (radius / 256))] graph direction.succ := by
  obtain ⟨representative, hC2, hvalue, hgradient⟩ :=
    exists_C2_representative_for_coordinate_graph chart data base hradius htarget drift regularizer forcing lift
      hdrift hregularizer hforcing hlift hnonzero graph hgraph hsource hweak
  have hsmooth := contDiffOn_infty_of_C2_coordinate_graph_representative chart data base
    (show 0 < radius / 256 by positivity) (show radius / 256 < radius / 128 by linarith)
    (show radius / 128 < radius by linarith) htarget drift regularizer forcing lift
    hdrift hregularizer hforcing hlift hnonzero graph hweak representative hC2 hvalue hgradient
  have hsmall : ball base (radius / 256) ⊆ ball base (radius / 128) := ball_subset_ball (by linarith)
  exact ⟨representative, hsmooth, ae_restrict_of_ae_restrict_of_subset hsmall hvalue,
    fun direction => ae_restrict_of_ae_restrict_of_subset hsmall (hgradient direction)⟩

theorem exists_interior_smooth_representative_of_variational_equation
    {domain : Set M} (data : SmoothInitialData M) (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hnonzero : ∀ point ∈ domain, regularizer point ≠ 0)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift.continuous hregularizer.continuous hforcing.continuous hlift function)
          (IntrinsicH1.valueMap data hcompact test)) :
    let chart := interiorSmoothCoordinateChart center
    let base := chart.chart center
    ∃ radius : ℝ, 0 < radius ∧ closedBall base radius ⊆ chart.chart.target ∧
      (∀ point ∈ closedBall base radius, chart.chart.symm point ∈ domain) ∧
      ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius),
        (∀ value, localGraph value ∈ W12 (ball base radius)) ∧
        (∀ value, (localGraph value 0 : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball base radius)]
            (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm) ∧
        ∃ representative : SpatialPoint → ℝ,
          ContDiffOn ℝ ∞ representative (ball base (radius / 256)) ∧
          representative =ᵐ[volume.restrict (ball base (radius / 256))]
            (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm ∧
          ∀ direction, partialD direction representative
            =ᵐ[volume.restrict (ball base (radius / 256))] localGraph function direction.succ := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  obtain ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hvalue, hweak, hsource⟩ :=
    exists_interior_localWeakSol_of_variational_equation data hopen hcompact center hcenter hinterior
      drift regularizer forcing lift hdrift.continuous hregularizer.continuous hforcing.continuous
      hlift function hequation
  obtain ⟨representative, hsmooth, hrepresentative, hgradient⟩ :=
    exists_smooth_representative_for_coordinate_graph chart data base hradius htarget
      drift regularizer forcing lift hdrift hregularizer hforcing hlift
      (fun point hp => hnonzero (chart.chart.symm point) (hinside point hp))
      (localGraph function) (hgraph function) hsource hweak
  have hsmall : ball base (radius / 256) ⊆ ball base radius := ball_subset_ball (by linarith)
  exact ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hvalue, representative, hsmooth,
    hrepresentative.trans (ae_restrict_of_ae_restrict_of_subset hsmall (hvalue function)), hgradient⟩

end JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE
