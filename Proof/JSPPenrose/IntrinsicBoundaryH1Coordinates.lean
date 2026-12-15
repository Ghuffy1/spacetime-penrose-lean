module

public import JSPPenrose.IntrinsicH1CoordinatePartials
public import JSPPenrose.BoundaryGeneratorEnergy
public import JSPPenrose.AnalyticChartMeasureDomination
public import EllipticPdes.Regularity.Interior.Support

/-!
The actual boundary generator graph extends continuously to intrinsic
H1. On a smaller upper half-ball its value is the measure-controlled
pullback of the global value. Smooth generators retain their classical
coordinate partials. The construction allows the local ball to cross
the artificial boundary of the generator domain.

The completion and restriction argument adapts IntrinsicH1LocalCoordinates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {domain : Set M}

local instance intrinsicBoundaryCoordinatesMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicBoundaryCoordinatesBorelSpace : BorelSpace M := ⟨rfl⟩

private def restrictBoundaryH1 (region : Set SpatialPoint) :
    H1amb (univ : Set SpatialPoint) →L[ℝ] H1amb region :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => L2D region)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index =>
      (restrictL2 (Ω := region)).comp
        ((extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) index)))

private theorem restrictBoundaryH1_ae (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (value : H1amb (univ : Set SpatialPoint)) (index : Fin 4) :
    (restrictBoundaryH1 region value index : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (value index : SpatialPoint → ℝ) := by
  change (restrictL2 (Ω := region) (extendL2 MeasurableSet.univ (value index)) : SpatialPoint → ℝ)
    =ᵐ[volume.restrict region] (value index : SpatialPoint → ℝ)
  exact coeFn_restrictL2_extendL2_of_subset MeasurableSet.univ hregion (subset_univ _) (value index)

private theorem restrictBoundaryH1_mem_W12 (region : Set SpatialPoint)
    (hregion : MeasurableSet region) (value : H1amb (univ : Set SpatialPoint))
    (hvalue : value ∈ W12 (univ : Set SpatialPoint)) :
    restrictBoundaryH1 region value ∈ W12 region := by
  let restricted := restrictBoundaryH1 region value
  have hweak : HasWeakGradOn region (restricted 0)
      (fun direction => restricted direction.succ) :=
    (EllipticPdes.Embedding.HasWeakGradOn.mono (subset_univ region)
      (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hvalue)).congr_ae
      (restrictBoundaryH1_ae region hregion value 0).symm
      (fun direction => (restrictBoundaryH1_ae region hregion value direction.succ).symm)
  have hnew := EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (Lp.memLp (restricted 0)) (fun direction => Lp.memLp (restricted direction.succ)) hweak
  have hequal : (WithLp.toLp 2 (Fin.cons ((Lp.memLp (restricted 0)).toLp (restricted 0))
      (fun direction => (Lp.memLp (restricted direction.succ)).toLp (restricted direction.succ))) :
      H1amb region) = restricted := by
    apply PiLp.ext
    intro index
    refine Fin.cases ?_ (fun direction => ?_) index
    · simpa only [PiLp.toLp_apply, Fin.cons_zero] using Lp.toLp_coeFn (restricted 0) (Lp.memLp _)
    · simpa only [PiLp.toLp_apply, Fin.cons_succ] using
        Lp.toLp_coeFn (restricted direction.succ) (Lp.memLp _)
  rw [hequal] at hnew
  exact hnew

theorem IntrinsicH1.exists_boundary_local_coordinate_map
    (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (patch : BoundaryScalarPatch data) :
    ∃ smaller : BoundaryScalarPatch data,
      smaller.center = patch.center ∧ smaller.change = patch.change ∧
      smaller.coordinates.coordinate = patch.coordinates.coordinate ∧
      smaller.coordinates.parametrization = patch.coordinates.parametrization ∧
      ∃ radius : ℝ, 0 < radius ∧ radius < smaller.radius ∧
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
  obtain ⟨smaller, hcenter, hchange, hcoordinate, hparametrization, henergy⟩ :=
    exists_smaller_boundary_generator_graph_bound_by_global_energy patch
  obtain ⟨measureRegion, hmeasureOpen, hmeasureCenter, hmeasureSubset,
    measureBound, reverseBound, hmeasureBound, hreverseBound, coordinate, inverse,
    hcoordinateMeasurable, hinverse, hcoordinateEq, hinverseEq,
    hcoordinateMeasure, hinverseMeasure⟩ := smaller.exists_local_measure_dominations
  obtain ⟨cutoff, _htrue, _hcutoffSupport⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) smaller.center.val).mem_iff.mp
      (hmeasureOpen.mem_nhds hmeasureCenter)
  have hgood : measureRegion ∩ {point : M | cutoff point = 1} ∈ 𝓝 smaller.center.val :=
    inter_mem (hmeasureOpen.mem_nhds hmeasureCenter) cutoff.eventuallyEq_one
  obtain ⟨innerRadius, hinnerPositive, hinnerTarget, hinnerMap⟩ :=
    smaller.coordinates.exists_inner_target_in_neighborhood _ hgood
  have hbase : smaller.coordinates.coordinate smaller.center.val = smaller.base := by
    change smaller.change.symm smaller.base = smaller.base
    exact smaller.inverse_base
  have hinnerTarget' : closedBall smaller.base innerRadius ∩ range (𝓡∂ 3) ⊆
      smaller.coordinates.target := by
    change closedBall (smaller.coordinates.coordinate smaller.center.val) innerRadius ∩
      range (𝓡∂ 3) ⊆ smaller.coordinates.target at hinnerTarget
    simpa only [hbase] using hinnerTarget
  have hinnerMap' : MapsTo smaller.coordinates.parametrization
      (closedBall smaller.base innerRadius ∩ range (𝓡∂ 3))
      (measureRegion ∩ {point : M | cutoff point = 1}) := by
    change MapsTo smaller.coordinates.parametrization
      (closedBall (smaller.coordinates.coordinate smaller.center.val) innerRadius ∩
        range (𝓡∂ 3)) (measureRegion ∩ {point : M | cutoff point = 1}) at hinnerMap
    simpa only [hbase] using hinnerMap
  let radius := min innerRadius smaller.radius / 2
  have hminPositive : 0 < min innerRadius smaller.radius := lt_min hinnerPositive smaller.radius_pos
  have hradius : 0 < radius := half_pos hminPositive
  have hinner : radius < innerRadius := (half_lt_self hminPositive).trans_le (min_le_left _ _)
  have hpatch : radius < smaller.radius := (half_lt_self hminPositive).trans_le (min_le_right _ _)
  let region := openUpperHalfBall (0 : SpatialIndex) smaller.base radius
  have hregionMeasurable : MeasurableSet region :=
    (isOpen_openUpperHalfBall (0 : SpatialIndex) smaller.base radius).measurableSet
  have hregionClosed {point : SpatialPoint} (hpoint : point ∈ region) :
      point ∈ closedBall smaller.base innerRadius ∩ range (𝓡∂ 3) := by
    refine ⟨closedBall_subset_closedBall hinner.le (ball_subset_closedBall hpoint.1), ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hregionTarget : region ⊆ smaller.coordinates.target :=
    fun _ hpoint => hinnerTarget' (hregionClosed hpoint)
  have hregionImage : region ⊆ smaller.coordinates.coordinate '' measureRegion := by
    intro point hpoint
    exact ⟨smaller.coordinates.parametrization point, (hinnerMap' (hregionClosed hpoint)).1,
      smaller.coordinates.coordinate_parametrization point (hregionTarget hpoint)⟩
  have hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hregionImage) hinverse).trans
      (hinverseMeasure.trans (by gcongr; exact Measure.restrict_le_self))
  have hinverseOn : ∀ point ∈ region, inverse point = smaller.coordinates.parametrization point :=
    fun point hpoint => hinverseEq point (hregionImage hpoint)
  obtain ⟨graphBound, hgraphBound, hgraphEstimate⟩ :=
    henergy cutoff cutoff.contMDiff cutoff.hasCompactSupport
  let rawGraph := boundaryGeneratorGraph smaller cutoff cutoff.contMDiff (domain := domain)
  let energyLinear : EnergyGenerator data domain hcompact →ₗ[ℝ] H1amb (univ : Set SpatialPoint) :=
    { toFun := fun function => rawGraph (EnergyGenerator.toSmooth data hcompact function)
      map_add' := fun first second => rawGraph.map_add _ _
      map_smul' := fun scalar function => rawGraph.map_smul scalar _ }
  let energyGraph : EnergyGenerator data domain hcompact →L[ℝ] H1amb (univ : Set SpatialPoint) :=
    energyLinear.mkContinuous (Real.sqrt graphBound) (by
      intro function
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      change ‖rawGraph (EnergyGenerator.toSmooth data hcompact function)‖ ^ 2 ≤
        (Real.sqrt graphBound * ‖function‖) ^ 2
      rw [mul_pow, Real.sq_sqrt hgraphBound, EnergyGenerator.norm_sq]
      exact hgraphEstimate domain hcompact (EnergyGenerator.toSmooth data hcompact function))
  let extendedGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (univ : Set SpatialPoint) :=
    energyGraph.fromCompletion
  have hwholeWeak (function : IntrinsicH1 data domain hcompact) :
      extendedGraph function ∈ W12 (univ : Set SpatialPoint) := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact (Submodule.isClosed_orthogonal _).preimage extendedGraph.continuous
    · intro generator
      rw [show extendedGraph generator = energyGraph generator from
        ContinuousLinearMap.fromCompletion_apply_coe energyGraph generator]
      exact boundaryGeneratorGraph_mem_W12 smaller cutoff cutoff.contMDiff
        (EnergyGenerator.toSmooth data hcompact generator)
  let localGraph := (restrictBoundaryH1 region).comp extendedGraph
  let pullback := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
  let localValue := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D region) 0).comp localGraph
  let pulledValue := pullback.comp (IntrinsicH1.valueMap data hcompact)
  have hlocalValue : localValue = pulledValue := by
    apply ContinuousLinearMap.ext
    intro function
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_eq localValue.continuous pulledValue.continuous
    · intro generator
      let scalar := EnergyGenerator.toSmooth data hcompact generator
      have hrawValue : (rawGraph scalar 0 : SpatialPoint → ℝ) =ᵐ[volume]
          boundaryGeneratorValue smaller cutoff scalar := by
        simpa only [Measure.restrict_univ] using
          boundaryGeneratorGraph_value_ae smaller cutoff cutoff.contMDiff scalar
      have hlocalRepresentative : (localValue generator : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          boundaryGeneratorValue smaller cutoff scalar := by
        have hequal : localValue generator = restrictBoundaryH1 region (rawGraph scalar) 0 := by
          change restrictBoundaryH1 region (extendedGraph generator) 0 = _
          rw [show extendedGraph generator = energyGraph generator from
            ContinuousLinearMap.fromCompletion_apply_coe energyGraph generator]
          rfl
        rw [hequal]
        exact (restrictBoundaryH1_ae region hregionMeasurable (rawGraph scalar) 0).trans
          (ae_restrict_of_ae hrawValue)
      have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
        ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
      have hvaluePullback := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
      have hpullbackRepresentative := ChartLpTransfer.pullback_ae_eq inverse hinverse
        measureBound hmeasureBound hdomination (EnergyGenerator.valueLp data hcompact generator)
      have hpulledValue : pulledValue generator = pullback (EnergyGenerator.valueLp data hcompact generator) := by
        change pullback (IntrinsicH1.valueMap data hcompact generator) = _
        rw [IntrinsicH1.valueMap_coe]
      apply Lp.ext
      filter_upwards [hlocalRepresentative, hpullbackRepresentative, hvaluePullback,
        ae_restrict_mem hregionMeasurable] with point hlocal hmap hvalue hpoint
      dsimp only [Function.comp_apply] at hvalue
      change localValue generator point = pulledValue generator point
      rw [hpulledValue, hlocal, hmap, hvalue,
        boundaryGeneratorValue_on_target smaller cutoff scalar (hregionTarget hpoint),
        hinverseOn point hpoint]
      have hcutoffOne : cutoff (smaller.coordinates.parametrization point) = 1 :=
        (hinnerMap' (hregionClosed hpoint)).2
      change cutoff (smaller.coordinates.parametrization point) *
          (scalar : M → ℝ) (smaller.coordinates.parametrization point) = _
      rw [hcutoffOne, one_mul]
  have hlocalWeak (function : IntrinsicH1 data domain hcompact) : localGraph function ∈ W12 region :=
    restrictBoundaryH1_mem_W12 region hregionMeasurable _ (hwholeWeak function)
  have hrepresentative (function : IntrinsicH1 data domain hcompact) :
      (localGraph function 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ smaller.coordinates.parametrization := by
    have hequal := congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map function)
      hlocalValue
    change localGraph function 0 = pulledValue function at hequal
    rw [hequal]
    have hrep := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.valueMap data hcompact function)
    apply hrep.trans
    filter_upwards [ae_restrict_mem hregionMeasurable] with point hpoint
    change IntrinsicH1.valueMap data hcompact function (inverse point) =
      IntrinsicH1.valueMap data hcompact function (smaller.coordinates.parametrization point)
    rw [hinverseOn point hpoint]
  refine ⟨smaller, hcenter, hchange, hcoordinate, hparametrization, radius, hradius, hpatch,
    inverse, hinverse, hinverseOn, measureBound, hmeasureBound, hdomination,
    localGraph, hlocalWeak, ?_, hrepresentative, ?_, ‖localGraph‖, norm_nonneg localGraph, ?_, ?_⟩
  · intro function
    exact congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map function) hlocalValue
  · intro function
    exact EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 (hlocalWeak function)
  · intro function direction
    exact (PiLp.norm_apply_le (localGraph function) direction.succ).trans (localGraph.le_opNorm function)
  · intro generator direction
    let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (EnergyGenerator.toSmooth data hcompact generator).property.1
    have hcoordinateSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (scalar ∘ smaller.coordinates.parametrization) smaller.coordinates.target :=
      (hscalar.comp_contMDiffOn smaller.coordinates.parametrization_smooth).contDiffOn
    have hcoordinates : ContDiffOn ℝ 1 (scalar ∘ smaller.coordinates.parametrization) region :=
      (hcoordinateSmooth.of_le (by norm_num)).mono hregionTarget
    have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
    have hscalarPullback := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalRep := hrepresentative (generator : IntrinsicH1 data domain hcompact)
    rw [IntrinsicH1.valueMap_coe] at hlocalRep
    have hscalarValue : (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] scalar ∘ smaller.coordinates.parametrization := by
      filter_upwards [hlocalRep, hscalarPullback, ae_restrict_mem hregionMeasurable]
        with point hlocal hscalarAt hpoint
      change localGraph (generator : IntrinsicH1 data domain hcompact) 0 point =
        scalar (smaller.coordinates.parametrization point)
      rw [hlocal]
      have hscalarAt' : EnergyGenerator.valueLp data hcompact generator (inverse point) =
          scalar (inverse point) := hscalarAt
      rwa [hinverseOn point hpoint] at hscalarAt'
    exact coordinate_partials_eq_of_mem_W12 (isOpen_openUpperHalfBall 0 smaller.base radius)
      (localGraph (generator : IntrinsicH1 data domain hcompact))
      (hlocalWeak (generator : IntrinsicH1 data domain hcompact))
      (scalar ∘ smaller.coordinates.parametrization) hcoordinates hscalarValue direction

end

end JSPPenrose.ManifoldMixedGraph
