module

public import JSPPenrose.IntrinsicScalarEnergy
public import JSPPenrose.InteriorGeneratorEnergy
public import JSPPenrose.LocalChartMeasureDomination
public import EllipticPdes.Regularity.Interior.Support
public import EllipticPdes.Embedding.GagliardoNirenberg

/-!
Every intrinsic H1 element has an actual weak H1 coordinate representative
on a ball about each interior manifold point. The local graph is obtained
by extending the bounded localized smooth graph map to the intrinsic
completion. Its value agrees with the measure-controlled pullback of the
global value, including when the ball crosses the artificial boundary of
the generator domain.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {domain : Set M}

local instance intrinsicLocalCoordinatesMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicLocalCoordinatesBorelSpace : BorelSpace M := ⟨rfl⟩

private def restrictWholeH1 (region : Set SpatialPoint) :
    H1amb (univ : Set SpatialPoint) →L[ℝ] H1amb region :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => L2D region)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index =>
      (restrictL2 (Ω := region)).comp
        ((extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) index)))

private theorem restrictWholeH1_apply (region : Set SpatialPoint)
    (value : H1amb (univ : Set SpatialPoint)) (index : Fin 4) :
    restrictWholeH1 region value index = restrictL2 (Ω := region)
      (extendL2 MeasurableSet.univ (value index)) := rfl

private theorem restrictWholeH1_ae (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (value : H1amb (univ : Set SpatialPoint)) (index : Fin 4) :
    (restrictWholeH1 region value index : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (value index : SpatialPoint → ℝ) := by
  rw [restrictWholeH1_apply]
  exact coeFn_restrictL2_extendL2_of_subset MeasurableSet.univ hregion (subset_univ _) (value index)

private theorem restrictWholeH1_mem_W12 (region : Set SpatialPoint)
    (hregion : MeasurableSet region) (value : H1amb (univ : Set SpatialPoint))
    (hvalue : value ∈ W12 (univ : Set SpatialPoint)) :
    restrictWholeH1 region value ∈ W12 region := by
  let restricted := restrictWholeH1 region value
  have hweak : HasWeakGradOn region (restricted 0)
      (fun direction => restricted direction.succ) := by
    have hwhole := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hvalue
    exact (EllipticPdes.Embedding.HasWeakGradOn.mono (subset_univ region) hwhole).congr_ae
      (restrictWholeH1_ae region hregion value 0).symm
      (fun direction => (restrictWholeH1_ae region hregion value direction.succ).symm)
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

theorem IntrinsicH1.exists_interior_local_coordinate_map
    (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    let chart := interiorSmoothCoordinateChart center
    ∃ radius : ℝ, 0 < radius ∧ closedBall (chart.chart center) radius ⊆ chart.chart.target ∧
      ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
        (∀ point ∈ ball (chart.chart center) radius, inverse point = chart.chart.symm point) ∧
        ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
          ∃ hdomination : Measure.map inverse (volume.restrict (ball (chart.chart center) radius)) ≤
            measureBound • data.volume,
            ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
                H1amb (ball (chart.chart center) radius),
              (∀ function, localGraph function ∈ W12 (ball (chart.chart center) radius)) ∧
              (∀ function, localGraph function 0 =
                ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound
                  hdomination (IntrinsicH1.valueMap data hcompact function)) ∧
              (∀ function, (localGraph function 0 : SpatialPoint → ℝ)
                =ᵐ[volume.restrict (ball (chart.chart center) radius)]
                  (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) ∧
              (∀ function, HasWeakGradOn (ball (chart.chart center) radius)
                (localGraph function 0) (fun direction => localGraph function direction.succ)) ∧
              ∃ constant : ℝ, 0 ≤ constant ∧ ∀ function (direction : SpatialIndex),
                ‖localGraph function direction.succ‖ ≤ constant * ‖function‖ := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  have hcenterSource : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hcenter
  obtain ⟨energyRegion, henergyOpen, henergyCenter, henergySource, henergy⟩ :=
    exists_interior_generator_graph_bound_by_global_energy data center hcenter
  obtain ⟨measureRegion, hmeasureOpen, hmeasureCenter, _hmeasureSource, measureBound, _reverseBound,
    hmeasureBound, _hreverseBound, _coordinate, inverse, _hcoordinate, hinverse,
    _hcoordinateEq, hinverseEq, _hcoordinateMeasure, hinverseMeasure⟩ :=
      data.exists_local_chart_measure_dominations center
  obtain ⟨cutoff, _htrue, hcutoffSupport⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) center).mem_iff.mp
      (henergyOpen.mem_nhds henergyCenter)
  have hgood : measureRegion ∩ {point : M | cutoff point = 1} ∈ 𝓝 center :=
    inter_mem (hmeasureOpen.mem_nhds hmeasureCenter) cutoff.eventuallyEq_one
  have htarget : chart.chart.target ∈ 𝓝 (chart.chart center) :=
    chart.chart.open_target.mem_nhds (chart.chart.map_source hcenterSource)
  have hpreimage : chart.chart.symm ⁻¹' (measureRegion ∩ {point : M | cutoff point = 1}) ∈
      𝓝 (chart.chart center) := (chart.chart.tendsto_symm hcenterSource) hgood
  obtain ⟨radius, hradius, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem htarget hpreimage)
  let region := ball (chart.chart center) radius
  have hregionTarget : region ⊆ chart.chart.target :=
    fun _ hpoint => (hball (ball_subset_closedBall hpoint)).1
  have hregionMeasure : region ⊆ (extChartAt (𝓡∂ 3) center) '' measureRegion := by
    intro point hpoint
    refine ⟨chart.chart.symm point, (hball (ball_subset_closedBall hpoint)).2.1, ?_⟩
    exact chart.chart.right_inv (hregionTarget hpoint)
  have hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hregionMeasure) hinverse).trans
      (hinverseMeasure.trans (by gcongr; exact Measure.restrict_le_self))
  have hinverseOn : ∀ point ∈ region, inverse point = chart.chart.symm point :=
    fun point hpoint => hinverseEq point (hregionMeasure hpoint)
  obtain ⟨graphBound, hgraphBound, hgraphEstimate⟩ := henergy cutoff cutoff.contMDiff
    cutoff.hasCompactSupport hcutoffSupport
  let rawGraph := interiorGeneratorGraph chart cutoff cutoff.contMDiff cutoff.hasCompactSupport
    (hcutoffSupport.trans henergySource) (domain := domain)
  let energyLinear : EnergyGenerator data domain hcompact →ₗ[ℝ] H1amb (univ : Set SpatialPoint) :=
    { toFun := fun function => rawGraph (EnergyGenerator.toSmooth data hcompact function)
      map_add' := fun first second => rawGraph.map_add _ _
      map_smul' := fun scalar function => rawGraph.map_smul scalar _ }
  let energyGraph : EnergyGenerator data domain hcompact →L[ℝ] H1amb (univ : Set SpatialPoint) :=
    energyLinear.mkContinuous (Real.sqrt graphBound) (by
      intro function
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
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
      exact interiorGeneratorGraph_mem_W12 chart cutoff cutoff.contMDiff cutoff.hasCompactSupport
        (hcutoffSupport.trans henergySource) (EnergyGenerator.toSmooth data hcompact generator)
  let localGraph := (restrictWholeH1 region).comp extendedGraph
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
          zeroExtendedScalar chart (localizedScalar cutoff scalar) := by
        have h := interiorGeneratorGraph_value_ae chart cutoff cutoff.contMDiff
          cutoff.hasCompactSupport (hcutoffSupport.trans henergySource) scalar
        simpa only [Measure.restrict_univ] using h
      have hlocalRepresentative : (localValue generator : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          zeroExtendedScalar chart (localizedScalar cutoff scalar) := by
        have hequal : localValue generator = restrictWholeH1 region (rawGraph scalar) 0 := by
          change restrictWholeH1 region (extendedGraph generator) 0 = _
          rw [show extendedGraph generator = energyGraph generator from
            ContinuousLinearMap.fromCompletion_apply_coe energyGraph generator]
          rfl
        rw [hequal]
        exact (restrictWholeH1_ae region isOpen_ball.measurableSet (rawGraph scalar) 0).trans
          (ae_restrict_of_ae hrawValue)
      have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
        ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
      have hvaluePullback := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
      have hpullbackRepresentative := ChartLpTransfer.pullback_ae_eq inverse hinverse
        measureBound hmeasureBound hdomination (EnergyGenerator.valueLp data hcompact generator)
      have hpulledValue : pulledValue generator =
          pullback (EnergyGenerator.valueLp data hcompact generator) := by
        change pullback (IntrinsicH1.valueMap data hcompact generator) = _
        rw [IntrinsicH1.valueMap_coe]
      apply Lp.ext
      filter_upwards [hlocalRepresentative, hpullbackRepresentative, hvaluePullback,
        ae_restrict_mem isOpen_ball.measurableSet] with point hlocal hmap hvalue hpoint
      dsimp only [Function.comp_apply] at hvalue
      change localValue generator point = pulledValue generator point
      rw [hpulledValue]
      rw [hlocal, hmap, hvalue]
      rw [zeroExtendedScalar_eq_on_target chart (localizedScalar cutoff scalar) (hregionTarget hpoint)]
      have hcutoffOne : cutoff (chart.chart.symm point) = 1 :=
        (hball (ball_subset_closedBall hpoint)).2.2
      change cutoff (chart.chart.symm point) * (scalar : M → ℝ) (chart.chart.symm point) =
        (scalar : M → ℝ) (inverse point)
      rw [hcutoffOne, one_mul, hinverseOn point hpoint]
  refine ⟨radius, hradius, fun point hpoint => (hball hpoint).1,
    inverse, hinverse, hinverseOn, measureBound, hmeasureBound, hdomination,
    localGraph, ?_, ?_, ?_, ?_, ‖localGraph‖, norm_nonneg localGraph, ?_⟩
  · intro function
    exact restrictWholeH1_mem_W12 region isOpen_ball.measurableSet _ (hwholeWeak function)
  · intro function
    exact congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map function) hlocalValue
  · intro function
    have hequal := congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map function)
      hlocalValue
    change localGraph function 0 = pulledValue function at hequal
    rw [hequal]
    have hrepresentative := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound
      hmeasureBound hdomination (IntrinsicH1.valueMap data hcompact function)
    apply hrepresentative.trans
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    change IntrinsicH1.valueMap data hcompact function (inverse point) =
      IntrinsicH1.valueMap data hcompact function (chart.chart.symm point)
    rw [hinverseOn point hpoint]
  · intro function
    exact EllipticPdes.Extension.hasWeakGradOn_of_mem_W12
      (restrictWholeH1_mem_W12 region isOpen_ball.measurableSet _ (hwholeWeak function))
  · intro function direction
    exact (PiLp.norm_apply_le (localGraph function) direction.succ).trans
      (localGraph.le_opNorm function)

end

end JSPPenrose.ManifoldMixedGraph
