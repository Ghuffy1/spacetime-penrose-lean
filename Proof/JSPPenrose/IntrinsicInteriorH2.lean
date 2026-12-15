module

public import JSPPenrose.IntrinsicLocalWeakPDE
public import JSPPenrose.ScalarInteriorH2
public import JSPPenrose.InteriorMetricWeakModel

/-!
Interior second weak derivatives of the actual intrinsic variational
solution. The local coordinate graph comes from the completion, and a
smooth uniformly elliptic extension of the metric coefficients supplies
the hypotheses of the established interior H2 estimate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicInteriorH2MeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicInteriorH2BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_interior_H2_estimate_for_coordinate_graph
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hsubset : compact ⊆ ball base radius) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (graph : H1amb (ball base radius)), graph ∈ W12 (ball base radius) →
        ∀ (source : SpatialPoint → ℝ)
          (hsource : MemLp source 2 (volume.restrict (ball base radius))),
          LocalWeakSol (ball base radius) (weightedInverseMetric (chart.metricInCoordinates data))
            (fun _ _ => 0) (fun _ => 0) source (graph 0) (fun direction => graph direction.succ) →
          ∀ first second : SpatialIndex, ∃ derivative : L2D compact,
            HasWeakDerivOn compact first
              (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph second.succ)))
              derivative ∧
            ‖derivative‖ ≤ constant * (‖hsource.toLp source‖ + ‖graph 0‖) := by
  obtain ⟨coefficient, neighborhood, ellipticity, bounds, hsmooth, _hsupport,
    _hneighborhoodOpen, hneighborhood, _hneighborhoodCompact, _hneighborhoodTarget,
    hequal, _hellipticity, helliptic, hbounds, hbound⟩ :=
      chart.exists_smooth_elliptic_density_extension data (closedBall base radius)
        (isCompact_closedBall base radius) ⟨base, mem_closedBall_self hradius.le⟩ htarget
  let operator : FullEllipticOp 3 := Elliptic.fullOpOfMatrixExtension coefficient
    hsmooth ellipticity helliptic bounds hbounds hbound
  have hcoefficients : IsC1Coeff operator.toEllipticCoeff :=
    Elliptic.isC1Coeff_of_smooth_matrix operator.toEllipticCoeff coefficient rfl
      hsmooth bounds hbounds hbound
  obtain ⟨constant, hconstant, hestimate⟩ := interior_H2_estimate_W12 (n := 2)
    operator isOpen_ball hcoefficients hcompact hsubset
  refine ⟨constant, hconstant, ?_⟩
  intro graph hgraph source hsource hweak first second
  have hweakExtended : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source (graph 0) (fun direction => graph direction.succ) := by
    apply localWeakSol_congr_principal_source isOpen_ball.measurableSet
      (weightedInverseMetric (chart.metricInCoordinates data)) coefficient
      source source (graph 0) (fun direction => graph direction.succ)
    · intro point hpoint
      exact (hequal (hneighborhood (ball_subset_closedBall hpoint))).symm
    · exact fun _ _ => rfl
    · exact hweak
  have hsolution : IsLocalWeakSolution operator (ball base radius) graph (hsource.toLp source) :=
    (isLocalWeakSolution_iff_localWeakSol operator hgraph EventuallyEq.rfl
      (fun _ => EventuallyEq.rfl) hsource.coeFn_toLp).mpr hweakExtended
  exact hestimate graph (hsource.toLp source) hsolution first second

theorem exists_interior_second_derivatives_of_variational_equation
    {domain : Set M} (data : SmoothInitialData M) (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift function) (IntrinsicH1.valueMap data hcompact test)) :
    let chart := interiorSmoothCoordinateChart center
    let base := chart.chart center
    ∃ radius : ℝ, 0 < radius ∧ closedBall base radius ⊆ chart.chart.target ∧
      (∀ point ∈ closedBall base radius, chart.chart.symm point ∈ domain) ∧
      ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius),
        (∀ value, localGraph value ∈ W12 (ball base radius)) ∧
        (∀ value, (localGraph value 0 : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball base radius)]
            (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm) ∧
        ∀ first second : SpatialIndex, ∃ derivative : L2D (closedBall base (radius / 2)),
          HasWeakDerivOn (closedBall base (radius / 2)) first
            (restrictL2 (Ω := closedBall base (radius / 2))
              (extendL2 isOpen_ball.measurableSet (localGraph function second.succ))) derivative := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  obtain ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hvalue, hweak, hsource⟩ :=
    exists_interior_localWeakSol_of_variational_equation data hopen hcompact center hcenter
      hinterior drift regularizer forcing lift hdrift hregularizer hforcing hlift function hequation
  have hhalf : radius / 2 < radius := by linarith
  obtain ⟨_constant, _hconstant, hestimate⟩ :=
    exists_interior_H2_estimate_for_coordinate_graph chart data base radius hradius htarget
      (closedBall base (radius / 2)) (isCompact_closedBall base (radius / 2))
      (closedBall_subset_ball hhalf)
  refine ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hvalue, ?_⟩
  intro first second
  obtain ⟨derivative, hderivative, _hbound⟩ := hestimate (localGraph function) (hgraph function)
    (coordinateSource chart data (localGraph function) drift regularizer forcing lift)
    hsource hweak first second
  exact ⟨derivative, hderivative⟩

end JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE
