module

public import JSPPenrose.IntrinsicLocalWeakPDE
public import JSPPenrose.IntrinsicInteriorH2
public import JSPPenrose.ShiftedH1InteriorC2

/-!
An interior C2 representative of the actual intrinsic H1 variational
solution. The completed coordinate graph supplies both value and weak
gradient. Smooth metric extension supplies the global elliptic operator,
and the fixed lift is retained in the nonlinear source.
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

local instance intrinsicInteriorC2MeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicInteriorC2BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_C2_representative_for_coordinate_graph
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
      ContDiffOn ℝ 2 representative (ball base (radius / 128)) ∧
      representative =ᵐ[volume.restrict (ball base (radius / 128))] (graph 0) ∧
      ∀ direction, (fun point => partialD direction representative point)
        =ᵐ[volume.restrict (ball base (radius / 128))] graph direction.succ := by
  classical
  let metric := chart.metricInCoordinates data
  let inverse : TensorField := fun point => (metric point)⁻¹
  let weight := fun point => chart.volumeDensity data point * drift (chart.chart.symm point)
  let reg := regularizer ∘ chart.chart.symm
  let force := fun point => chart.volumeDensity data point * forcing (chart.chart.symm point)
  let scalarLift := lift ∘ chart.chart.symm
  let sourceFunction := coordinateSource chart data graph drift regularizer forcing lift
  let source := hsource.toLp sourceFunction
  have hmetric (point : SpatialPoint) (hp : point ∈ closedBall base radius) :
      ContDiffAt ℝ ∞ metric point := chart.metricInCoordinates_contDiffAt data (htarget hp)
  have hmetricPositive (point : SpatialPoint) (hp : point ∈ closedBall base radius) :
      (metric point).PosDef := chart.metricInCoordinates_posDef data (htarget hp)
  have hinverse (point : SpatialPoint) (hp : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 inverse point :=
    (contDiffAt_tensor_inverse (hmetric point hp) (hmetricPositive point hp).det_pos.ne').of_le (by simp)
  have hweight (point : SpatialPoint) (hp : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 weight point :=
    ((chart.volumeDensity_contDiffAt data (htarget hp)).mul
      (chart.scalar_contDiffAt drift hdrift (htarget hp))).of_le (by simp)
  have hreg (point : SpatialPoint) (hp : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 reg point :=
    (chart.scalar_contDiffAt regularizer hregularizer (htarget hp)).of_le (by simp)
  have hforce (point : SpatialPoint) (hp : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 force point :=
    ((chart.volumeDensity_contDiffAt data (htarget hp)).mul
      (chart.scalar_contDiffAt forcing hforcing (htarget hp))).of_le (by simp)
  have hliftCoordinate (point : SpatialPoint) (hp : point ∈ closedBall base radius) :
      ContDiffAt ℝ 4 scalarLift point :=
    (chart.scalar_contDiffAt lift hlift (htarget hp)).of_le (by simp)
  obtain ⟨matrix, neighborhood, ellipticity, bounds, hmatrix, _hsupport,
    _hneighborhoodOpen, hneighborhood, _hneighborhoodCompact, _hneighborhoodTarget,
    hmatrixEqual, _hellipticity, helliptic, hbounds, hbound⟩ :=
    chart.exists_smooth_elliptic_density_extension data (closedBall base radius)
      (isCompact_closedBall _ _) ⟨base, mem_closedBall_self hradius.le⟩ htarget
  let operator : FullEllipticOp 3 := Elliptic.fullOpOfMatrixExtension matrix
    hmatrix ellipticity helliptic bounds hbounds hbound
  have hprincipal : IsCkCoeff operator.toEllipticCoeff 3 :=
    WeakRegularizedSource.isCkCoeff_of_smooth_matrix operator.toEllipticCoeff matrix rfl
      hmatrix bounds hbounds hbound 3
  have hmatrixWeak : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      sourceFunction (graph 0) (fun direction => graph direction.succ) := by
    apply localWeakSol_congr_principal_source isOpen_ball.measurableSet
      (weightedInverseMetric metric) matrix sourceFunction sourceFunction
      (graph 0) (fun direction => graph direction.succ)
    · intro point hp
      exact (hmatrixEqual (hneighborhood (ball_subset_closedBall hp))).symm
    · exact fun _ _ => rfl
    · exact hweak
  have hsourceClass : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source (graph 0) (fun direction => graph direction.succ) :=
    localWeakSol_congr_representatives operator Filter.EventuallyEq.rfl
      hsource.coeFn_toLp.symm (fun _ => Filter.EventuallyEq.rfl) hmatrixWeak
  have hsourceFormula : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (inverse point))
        (WithLp.toLp 2 (fun direction => graph direction.succ point) + gradient scalarLift point)
        (reg point) + force point := by
    filter_upwards [hsource.coeFn_toLp, coordinateGradientMap_ae (ball base radius) graph]
      with point hs hg
    rw [hs]
    simp only [sourceFunction, coordinateSource, weight, reg, force, scalarLift,
      metric, inverse, coordinatePrincipal, Function.comp_apply]
    rw [hg]
    ring
  obtain ⟨representative, hC2, hvalue, hgradient⟩ :=
    WeakRegularizedSource.exists_C2_representative_of_shifted_regularized_H1_solution
      operator hprincipal rfl rfl base (show 0 < radius / 2 by positivity)
      (show radius / 2 < radius by linarith) inverse weight reg force scalarLift
      hinverse hweight hreg hforce hliftCoordinate
      (fun point hp => coordinatePrincipal_symmetric (hmetricPositive point hp))
      (fun point hp vector hvector => coordinatePrincipal_positive (hmetricPositive point hp) vector hvector)
      hnonzero (graph 0) source (fun direction => graph direction.succ)
      (fun direction => hasWeakDerivOn_of_mem_W12 hgraph direction) hsourceFormula hsourceClass
  have hradiusIdentity : radius / 2 / 64 = radius / 128 := by ring
  refine ⟨representative, ?_, ?_, ?_⟩
  · simpa only [hradiusIdentity] using hC2
  · simpa only [hradiusIdentity] using hvalue
  · simpa only [hradiusIdentity] using hgradient

theorem exists_interior_C2_representative_of_variational_equation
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
        LocalWeakSol (ball base radius) (weightedInverseMetric (chart.metricInCoordinates data))
          (fun _ _ => 0) (fun _ => 0)
          (coordinateSource chart data (localGraph function) drift regularizer forcing lift)
          (localGraph function 0) (fun direction => localGraph function direction.succ) ∧
        MemLp (coordinateSource chart data (localGraph function) drift regularizer forcing lift)
          2 (volume.restrict (ball base radius)) ∧
        ∃ representative : SpatialPoint → ℝ,
          ContDiffOn ℝ 2 representative (ball base (radius / 128)) ∧
          representative =ᵐ[volume.restrict (ball base (radius / 128))]
            (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm ∧
          ∀ direction, (fun point => partialD direction representative point)
            =ᵐ[volume.restrict (ball base (radius / 128))] localGraph function direction.succ := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  obtain ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hvalue, hweak, hsource⟩ :=
    exists_interior_localWeakSol_of_variational_equation data hopen hcompact center hcenter hinterior
      drift regularizer forcing lift hdrift.continuous hregularizer.continuous hforcing.continuous
      hlift function hequation
  obtain ⟨representative, hC2, hrepresentative, hgradient⟩ :=
    exists_C2_representative_for_coordinate_graph chart data base hradius htarget
      drift regularizer forcing lift hdrift hregularizer hforcing hlift
      (fun point hp => hnonzero (chart.chart.symm point) (hinside point hp))
      (localGraph function) (hgraph function) hsource hweak
  have hsubset : ball base (radius / 128) ⊆ ball base radius := ball_subset_ball (by linarith)
  refine ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hvalue, hweak, hsource,
    representative, hC2, ?_, hgradient⟩
  exact hrepresentative.trans (ae_restrict_of_ae_restrict_of_subset hsubset (hvalue function))

end JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE
