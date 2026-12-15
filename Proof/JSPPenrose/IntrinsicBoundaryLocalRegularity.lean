module

public import JSPPenrose.IntrinsicBoundaryH1Coordinates
public import JSPPenrose.IntrinsicBoundaryReflection

/-!
A physical boundary point lying in an open variational domain has a
smaller sheared coordinate half-ball contained in that domain. Restricting
the completed coordinate graph preserves its weak derivatives and its
measure-controlled value representative. The variational equation then
gives a reflected weak solution with local second weak derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal
  RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicBoundaryLocalRegularityMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicBoundaryLocalRegularityBorelSpace : BorelSpace M := ⟨rfl⟩

private def restrictBoundaryGraph {outer : Set SpatialPoint} (houter : MeasurableSet outer)
    (inner : Set SpatialPoint) : H1amb outer →L[ℝ] H1amb inner :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => L2D inner)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index =>
      (restrictL2 (Ω := inner)).comp
        ((extendL2 houter).toContinuousLinearMap.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D outer) index)))

private theorem restrictBoundaryGraph_ae {outer inner : Set SpatialPoint}
    (houter : MeasurableSet outer) (hinner : MeasurableSet inner)
    (hsubset : inner ⊆ outer) (value : H1amb outer) (index : Fin 4) :
    (restrictBoundaryGraph houter inner value index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict inner] (value index : SpatialPoint → ℝ) := by
  change (restrictL2 (Ω := inner) (extendL2 houter (value index)) : SpatialPoint → ℝ)
    =ᵐ[volume.restrict inner] (value index : SpatialPoint → ℝ)
  exact coeFn_restrictL2_extendL2_of_subset houter hinner hsubset (value index)

private theorem restrictBoundaryGraph_mem_W12 {outer inner : Set SpatialPoint}
    (houter : MeasurableSet outer) (hinner : MeasurableSet inner)
    (hsubset : inner ⊆ outer) (value : H1amb outer) (hvalue : value ∈ W12 outer) :
    restrictBoundaryGraph houter inner value ∈ W12 inner := by
  let restricted := restrictBoundaryGraph houter inner value
  have hweak : HasWeakGradOn inner (restricted 0)
      (fun direction => restricted direction.succ) :=
    (EllipticPdes.Embedding.HasWeakGradOn.mono hsubset
      (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hvalue)).congr_ae
      (restrictBoundaryGraph_ae houter hinner hsubset value 0).symm
      (fun direction => (restrictBoundaryGraph_ae houter hinner hsubset value direction.succ).symm)
  have hnew := EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (Lp.memLp (restricted 0)) (fun direction => Lp.memLp (restricted direction.succ)) hweak
  have hequal : (WithLp.toLp 2 (Fin.cons ((Lp.memLp (restricted 0)).toLp (restricted 0))
      (fun direction => (Lp.memLp (restricted direction.succ)).toLp (restricted direction.succ))) :
      H1amb inner) = restricted := by
    apply PiLp.ext
    intro index
    refine Fin.cases ?_ (fun direction => ?_) index
    · simpa only [PiLp.toLp_apply, Fin.cons_zero] using Lp.toLp_coeFn (restricted 0) (Lp.memLp _)
    · simpa only [PiLp.toLp_apply, Fin.cons_succ] using
        Lp.toLp_coeFn (restricted direction.succ) (Lp.memLp _)
  rw [hequal] at hnew
  exact hnew

theorem IntrinsicH1.exists_boundary_local_coordinate_map_inside_open
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (patch : BoundaryScalarPatch data)
    (hcenterDomain : patch.center.val ∈ domain) :
    ∃ smaller : BoundaryScalarPatch data,
      smaller.center = patch.center ∧ smaller.change = patch.change ∧
      smaller.coordinates.coordinate = patch.coordinates.coordinate ∧
      smaller.coordinates.parametrization = patch.coordinates.parametrization ∧
      ∃ radius : ℝ, 0 < radius ∧ radius < smaller.radius ∧
        (∀ point ∈ ball smaller.base radius ∩ range (𝓡∂ 3),
          smaller.coordinates.parametrization point ∈ domain) ∧
        ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
          (∀ point ∈ openUpperHalfBall (0 : SpatialIndex) smaller.base radius,
            inverse point = smaller.coordinates.parametrization point) ∧
          ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
            ∃ hdomination : Measure.map inverse
                (volume.restrict (openUpperHalfBall (0 : SpatialIndex) smaller.base radius)) ≤
                  measureBound • data.volume,
              ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
                  H1amb (openUpperHalfBall (0 : SpatialIndex) smaller.base radius),
                (∀ function, localGraph function ∈ W12
                  (openUpperHalfBall (0 : SpatialIndex) smaller.base radius)) ∧
                (∀ function, localGraph function 0 =
                  ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
                    (IntrinsicH1.valueMap data hcompact function)) ∧
                (∀ function, (localGraph function 0 : SpatialPoint → ℝ)
                  =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) smaller.base radius)]
                    (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘
                      smaller.coordinates.parametrization) ∧
                (∀ function, HasWeakGradOn (openUpperHalfBall (0 : SpatialIndex) smaller.base radius)
                  (localGraph function 0) (fun direction => localGraph function direction.succ)) ∧
                ∃ constant : ℝ, 0 ≤ constant ∧
                  (∀ function (direction : SpatialIndex),
                    ‖localGraph function direction.succ‖ ≤ constant * ‖function‖) ∧
                  ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
                    (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ :
                      SpatialPoint → ℝ)
                      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) smaller.base radius)]
                        partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
                          smaller.coordinates.parametrization) := by
  obtain ⟨smaller, hcenter, hchange, hcoordinate, hparametrization,
    outerRadius, houterPositive, houterPatch, inverse, hinverse, hinverseEq,
    measureBound, hmeasureBound, houterDomination, outerGraph, houterGraph,
    _houterValue, houterRepresentative, _houterWeak, _outerConstant, _houterConstant,
    _houterEstimate, hgenerator⟩ :=
    IntrinsicH1.exists_boundary_local_coordinate_map data hcompact patch
  have hsmallerDomain : smaller.center.val ∈ domain := by
    simpa only [hcenter] using hcenterDomain
  obtain ⟨insideRadius, hinsidePositive, _hinsideTarget, hinsideMap⟩ :=
    smaller.coordinates.exists_inner_target_in_neighborhood domain
      (hopen.mem_nhds hsmallerDomain)
  have hbase : smaller.coordinates.coordinate smaller.center.val = smaller.base := by
    change smaller.change.symm smaller.base = smaller.base
    exact smaller.inverse_base
  have hinsideMap' : MapsTo smaller.coordinates.parametrization
      (closedBall smaller.base insideRadius ∩ range (𝓡∂ 3)) domain := by
    change MapsTo smaller.coordinates.parametrization
      (closedBall (smaller.coordinates.coordinate smaller.center.val) insideRadius ∩
        range (𝓡∂ 3)) domain at hinsideMap
    simpa only [hbase] using hinsideMap
  let radius := min outerRadius insideRadius / 2
  have hminimum : 0 < min outerRadius insideRadius := lt_min houterPositive hinsidePositive
  have hradius : 0 < radius := half_pos hminimum
  have hradiusOuter : radius < outerRadius :=
    (half_lt_self hminimum).trans_le (min_le_left _ _)
  have hradiusInside : radius < insideRadius :=
    (half_lt_self hminimum).trans_le (min_le_right _ _)
  have hradiusPatch : radius < smaller.radius := hradiusOuter.trans houterPatch
  have hinside : ∀ point ∈ ball smaller.base radius ∩ range (𝓡∂ 3),
      smaller.coordinates.parametrization point ∈ domain := by
    intro point hpoint
    exact hinsideMap' ⟨closedBall_subset_closedBall hradiusInside.le
      (ball_subset_closedBall hpoint.1), hpoint.2⟩
  let outer := openUpperHalfBall (0 : SpatialIndex) smaller.base outerRadius
  let inner := openUpperHalfBall (0 : SpatialIndex) smaller.base radius
  have houterMeasurable : MeasurableSet outer :=
    (isOpen_openUpperHalfBall (0 : SpatialIndex) smaller.base outerRadius).measurableSet
  have hinnerMeasurable : MeasurableSet inner :=
    (isOpen_openUpperHalfBall (0 : SpatialIndex) smaller.base radius).measurableSet
  have hsubset : inner ⊆ outer :=
    fun _ hpoint => ⟨ball_subset_ball hradiusOuter.le hpoint.1, hpoint.2⟩
  have hinverseOn : ∀ point ∈ inner, inverse point = smaller.coordinates.parametrization point :=
    fun point hpoint => hinverseEq point (hsubset hpoint)
  have hdomination : Measure.map inverse (volume.restrict inner) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans houterDomination
  let localGraph := (restrictBoundaryGraph houterMeasurable inner).comp outerGraph
  have hgraph (function : IntrinsicH1 data domain hcompact) : localGraph function ∈ W12 inner :=
    restrictBoundaryGraph_mem_W12 houterMeasurable hinnerMeasurable hsubset _ (houterGraph function)
  have hrepresentative (function : IntrinsicH1 data domain hcompact) :
      (localGraph function 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict inner]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ smaller.coordinates.parametrization :=
    (restrictBoundaryGraph_ae houterMeasurable hinnerMeasurable hsubset (outerGraph function) 0).trans
      (ae_restrict_of_ae_restrict_of_subset hsubset (houterRepresentative function))
  have hvalue (function : IntrinsicH1 data domain hcompact) : localGraph function 0 =
      ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
        (IntrinsicH1.valueMap data hcompact function) := by
    apply Lp.ext
    have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound
      hdomination (IntrinsicH1.valueMap data hcompact function)
    filter_upwards [hrepresentative function, hpullback, ae_restrict_mem hinnerMeasurable]
      with point hlocal hpulled hpoint
    change localGraph function 0 point =
      ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
        (IntrinsicH1.valueMap data hcompact function) point
    rw [hlocal, hpulled]
    change IntrinsicH1.valueMap data hcompact function (smaller.coordinates.parametrization point) =
      IntrinsicH1.valueMap data hcompact function (inverse point)
    rw [hinverseOn point hpoint]
  refine ⟨smaller, hcenter, hchange, hcoordinate, hparametrization, radius, hradius,
    hradiusPatch, hinside, inverse, hinverse, hinverseOn, measureBound, hmeasureBound,
    hdomination, localGraph, hgraph, hvalue, hrepresentative, ?_,
    ‖localGraph‖, norm_nonneg localGraph, ?_, ?_⟩
  · intro function
    exact EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 (hgraph function)
  · intro function direction
    exact (PiLp.norm_apply_le (localGraph function) direction.succ).trans
      (localGraph.le_opNorm function)
  · intro generator direction
    exact (restrictBoundaryGraph_ae houterMeasurable hinnerMeasurable hsubset
      (outerGraph (generator : IntrinsicH1 data domain hcompact)) direction.succ).trans
        (ae_restrict_of_ae_restrict_of_subset hsubset (hgenerator generator direction))

namespace IntrinsicBoundaryPDE

theorem exists_reflected_H2_at_boundary_point
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (point : BoundaryPoint M) (hpoint : point.val ∈ domain)
    (endChart : AsymptoticEnd M) (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift function) (IntrinsicH1.valueMap data hcompact test)) :
    ∃ patch : BoundaryScalarPatch data, patch.center = point ∧
      ∃ radius : ℝ, 0 < radius ∧ radius < patch.radius ∧
        (∀ coordinate ∈ ball patch.base radius ∩ range (𝓡∂ 3),
          patch.coordinates.parametrization coordinate ∈ domain) ∧
        ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
            H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius),
          (∀ value, localGraph value ∈ W12
            (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ∧
          (∀ value, (localGraph value 0 : SpatialPoint → ℝ)
            =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
              (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ patch.coordinates.parametrization) ∧
          ∃ operator : FullEllipticOp 3,
            Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
            operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
            (∀ coordinate ∈ ball patch.base (radius / 2),
              operator.a coordinate =
                reflectedMatrix 0 (weightedInverseMetric patch.regularityMetric) coordinate) ∧
            ∃ reflectedGraph : H1amb (ball patch.base (radius / 2)),
              ∃ reflectedSource : L2D (ball patch.base (radius / 2)),
                IsLocalWeakSolution operator (ball patch.base (radius / 2))
                  reflectedGraph reflectedSource ∧
                ((reflectedGraph 0 : SpatialPoint → ℝ)
                  =ᵐ[volume.restrict (ball patch.base (radius / 2))]
                    evenExtension 0 (localGraph function 0)) ∧
                (∀ direction : SpatialIndex,
                  (reflectedGraph direction.succ : SpatialPoint → ℝ)
                    =ᵐ[volume.restrict (ball patch.base (radius / 2))]
                      gradientExtension 0 (fun index => localGraph function index.succ) direction) ∧
                ((reflectedSource : SpatialPoint → ℝ)
                  =ᵐ[volume.restrict (ball patch.base (radius / 2))]
                    evenExtension 0 (coordinateSource data patch (localGraph function)
                      drift regularizer forcing lift)) ∧
                ∃ constant : ℝ, 0 ≤ constant ∧
                  ∀ first second : SpatialIndex,
                    ∃ derivative : L2D (closedBall patch.base (radius / 4)),
                      HasWeakDerivOn (closedBall patch.base (radius / 4)) first
                        (restrictL2 (Ω := closedBall patch.base (radius / 4))
                          (extendL2 isOpen_ball.measurableSet (reflectedGraph second.succ))) derivative ∧
                      ‖derivative‖ ≤ constant * (‖reflectedSource‖ + ‖reflectedGraph 0‖) := by
  obtain ⟨initialPatch, hinitialCenter⟩ := BoundaryScalarPatch.exists_centered data point
  have hinitialDomain : initialPatch.center.val ∈ domain := by
    simpa only [hinitialCenter] using hpoint
  obtain ⟨patch, hcenter, _hchange, _hcoordinate, _hparametrization,
    radius, hradius, hradiusPatch, hinside, inverse, hinverse, hinverseEq,
    measureBound, hmeasureBound, hdomination, localGraph, hgraph, _hvalue,
    hrepresentative, _hweak, _constant, _hconstant, _hestimate, _hgenerator⟩ :=
    IntrinsicH1.exists_boundary_local_coordinate_map_inside_open
      data hcompact hopen initialPatch hinitialDomain
  refine ⟨patch, hcenter.trans hinitialCenter, radius, hradius, hradiusPatch,
    hinside, localGraph, hgraph, hrepresentative, ?_⟩
  exact exists_reflected_H2_of_variational_equation data hcompact patch endChart
    radius hradius hradiusPatch hinside inverse hinverse hinverseEq
    measureBound hmeasureBound hdomination localGraph hgraph hrepresentative
    drift regularizer forcing lift hdrift hregularizer hforcing hlift function hequation

end IntrinsicBoundaryPDE

end

end JSPPenrose.ManifoldMixedGraph
