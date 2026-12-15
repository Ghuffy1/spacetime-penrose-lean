module

public import ActualAxialFlux
public import UniformSingleElliptic

/-! Common axial Holder constants for bounded scalar forcing in the fixed-axis equation. -/

@[expose] public section

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans

/-- The constants precede every measurable coefficient and every weak Hessian in the family. -/
theorem exists_uniform_inhomogeneous_axial_holder
    (center : EuclideanSpace ℝ (Fin 3)) (radius lower size forcingBound : ℝ)
    (hradius : 0 < radius) (hlower : 0 < lower) (hsize : 0 ≤ size) (hforcingBound : 0 ≤ forcingBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (function : EuclideanSpace ℝ (Fin 3) → ℝ)
      (first : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (second : Fin 3 → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        function (gradCLM first) volume →
      (∀ row, EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        (first row) (second row) volume) →
      ∀ (hfirstLp : ∀ row, MemLp (first row) 2 (volume.restrict (ball center radius))),
      (∀ row column, MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict (ball center radius))) →
      ∀ (axis : Fin 3) (coefficient : EuclideanSpace ℝ (Fin 3) → ℝ),
      AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        lower ≤ coefficient point ∧ coefficient point ≤ 1) →
      ∀ scalarSource : SpatialPoint → ℝ,
      MemLp scalarSource 6 (volume.restrict (ball center radius)) →
      (eLpNorm scalarSource 6 (volume.restrict (ball center radius))).toReal ≤ forcingBound →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        (∑ row, second row point (EuclideanSpace.single row 1)) +
          (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = scalarSource point) →
      ‖(hfirstLp axis).toLp (first axis)‖ ≤ size →
      ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn representative (ball center (radius / 4)) ∧
        (representative =ᵐ[volume.restrict (ball center (radius / 4))] first axis) ∧
        (∀ x ∈ ball center (radius / 4), ∀ y ∈ ball center (radius / 4),
          |representative y - representative x| ≤ constant * dist y x ^ exponent) ∧
        (ContinuousOn (first axis) (ball center (radius / 4)) →
          EqOn representative (first axis) (ball center (radius / 4))) := by
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall center radius).measure_lt_top⟩
  obtain ⟨threshold, hthreshold, hessential⟩ :=
    DeGiorgi.uniform_essential_bound isOpen_ball lower 1 hlower zero_le_one
      center (radius / 2) radius (by positivity) (by linarith) Subset.rfl
  let amplitude := 1 + size / Real.sqrt threshold + forcingBound
  have hsqrt : 0 < Real.sqrt threshold := Real.sqrt_pos.mpr hthreshold
  have hamplitude : 0 < amplitude := by dsimp only [amplitude]; positivity
  have hscaledSize : size ^ 2 ≤ threshold * amplitude ^ 2 := by
    have hproduct : Real.sqrt threshold * amplitude = Real.sqrt threshold + size + Real.sqrt threshold * forcingBound := by
      dsimp only [amplitude]
      field_simp [hsqrt.ne'] <;> ring
    have hcomparison : size ≤ Real.sqrt threshold * amplitude := by
      rw [hproduct]
      nlinarith [mul_nonneg hsqrt.le hforcingBound]
    calc
      size ^ 2 ≤ (Real.sqrt threshold * amplitude) ^ 2 :=
        (sq_le_sq₀ hsize (mul_nonneg hsqrt.le hamplitude.le)).mpr hcomparison
      _ = threshold * amplitude ^ 2 := by rw [mul_pow, Real.sq_sqrt hthreshold.le]
  obtain ⟨exponent, hexponent, constant, hconstant, hholder⟩ :=
    DeGiorgi.exists_uniform_bounded_single_elliptic_holder
      (radius / 2) lower 1 forcingBound (-amplitude) amplitude (by positivity) hlower zero_le_one
      hforcingBound (by linarith)
  refine ⟨exponent, hexponent, constant, hconstant, ?_⟩
  intro function first second hfirst hsecond hfirstLp hsecondLp axis coefficient
    hcoefficient hcoefficientRange scalarSource hsource hsourceBound hequation hsizeBound
  obtain ⟨graph, hgraph, hvalue, hpartials, flux, forcing, hforcing,
    hforcingSix, hforcingNorm, hfluxModel, hweak⟩ :=
    exists_inhomogeneous_derivative_graph_and_flux ⟨ball center radius, isOpen_ball⟩
      function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
      hsource hequation
  have hforcingSize : (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal ≤ forcingBound := by
    exact (congrArg ENNReal.toReal hforcingNorm).le.trans hsourceBound
  have hforcingAmplitude : (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal ≤ amplitude := by
    apply hforcingSize.trans
    dsimp only [amplitude]
    linarith [div_nonneg hsize hsqrt.le]
  let operator := fun point => diagonalOperator axis (coefficient point)
  have hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
      lower * ‖vector‖ ^ 2 ≤ inner ℝ (operator point vector) vector := by
    filter_upwards [hcoefficientRange] with point hpoint
    exact (diagonalOperator_bounds axis lower (coefficient point) hlower hpoint.1 hpoint.2).1
  have hoperatorBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖operator point‖ ≤ 1 := by
    filter_upwards [hcoefficientRange] with point hpoint
    exact (diagonalOperator_bounds axis lower (coefficient point) hlower hpoint.1 hpoint.2).2
  have hvalueClass : graph 0 = (hfirstLp axis).toLp (first axis) :=
    Lp.ext (hvalue.trans (hfirstLp axis).coeFn_toLp.symm)
  have hvalueSize : ‖graph 0‖ ^ 2 ≤ threshold * amplitude ^ 2 := by
    rw [hvalueClass]
    exact ((sq_le_sq₀ (norm_nonneg _) hsize).mpr hsizeBound).trans hscaledSize
  have hrange := hessential operator graph hgraph flux forcing hcoercive hoperatorBound
    hfluxModel hweak hforcingSix amplitude hamplitude
      hforcingAmplitude hvalueSize
  have hsubset : ball center (radius / 2) ⊆ ball center radius :=
    ball_subset_ball (by linarith)
  obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph, hcomponents,
    hrestrictedForcing, hrestrictedCoercive, hrestrictedBound, hrestrictedFlux, hrestrictedWeak⟩ :=
    exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset graph hgraph operator flux forcing lower 1 hcoercive hoperatorBound hfluxModel hweak
  obtain ⟨hrestrictedSix, hrestrictedNorm⟩ :=
    restricted_forcing_six_bound hsubset forcing hforcingSix restrictedForcing hrestrictedForcing
  have hrestrictedRange : ∀ᵐ point ∂volume.restrict (ball center (radius / 2)),
      -amplitude ≤ restrictedGraph 0 point ∧ restrictedGraph 0 point ≤ amplitude := by
    filter_upwards [hcomponents 0, hrange] with point hcomponent hrangePoint
    rw [hcomponent]
    exact abs_le.mp hrangePoint
  obtain ⟨representative, hcontinuous, hequal, hmodulus⟩ :=
    hholder center restrictedGraph hrestrictedGraph operator restrictedFlux restrictedForcing
      hrestrictedCoercive hrestrictedBound hrestrictedFlux hrestrictedWeak hrestrictedSix
      (hrestrictedNorm.trans hforcingSize) hrestrictedRange
  have hradiusIdentity : radius / 2 / 2 = radius / 4 := by ring
  rw [hradiusIdentity] at hcontinuous hequal hmodulus
  have hsmall : ball center (radius / 4) ⊆ ball center (radius / 2) :=
    ball_subset_ball (by linarith)
  have hrepresentative : representative =ᵐ[volume.restrict (ball center (radius / 4))]
      first axis := by
    filter_upwards [hequal, ae_restrict_of_ae_restrict_of_subset hsmall (hcomponents 0),
      ae_restrict_of_ae_restrict_of_subset (hsmall.trans hsubset) hvalue]
      with point hrep hgraphPoint hfirstPoint
    exact hrep.trans (hgraphPoint.trans hfirstPoint)
  refine ⟨representative, hcontinuous, hrepresentative, hmodulus, ?_⟩
  intro hfirstContinuous
  exact Measure.eqOn_open_of_ae_eq hrepresentative isOpen_ball hcontinuous hfirstContinuous


theorem exists_uniform_bounded_source_axial_holder
    (center : SpatialPoint) (radius lower size sourceBound : ℝ)
    (hradius : 0 < radius) (hlower : 0 < lower)
    (hsize : 0 ≤ size) (hsourceBound : 0 ≤ sourceBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
      (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ),
      EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        function (gradCLM first) volume →
      (∀ row, EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        (first row) (second row) volume) →
      ∀ hfirstLp : (∀ row, MemLp (first row) 2 (volume.restrict (ball center radius))),
      (∀ row column, MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict (ball center radius))) →
      ∀ (axis : SpatialIndex) (coefficient scalarSource : SpatialPoint → ℝ),
      AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        lower ≤ coefficient point ∧ coefficient point ≤ 1) →
      AEStronglyMeasurable scalarSource (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius), |scalarSource point| ≤ sourceBound) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        (∑ row, second row point (EuclideanSpace.single row 1)) +
          (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = scalarSource point) →
      ‖(hfirstLp axis).toLp (first axis)‖ ≤ size →
      ∃ representative : SpatialPoint → ℝ,
        ContinuousOn representative (ball center (radius / 4)) ∧
        (representative =ᵐ[volume.restrict (ball center (radius / 4))] first axis) ∧
        (∀ x ∈ ball center (radius / 4), ∀ y ∈ ball center (radius / 4),
          |representative y - representative x| ≤ constant * dist y x ^ exponent) ∧
        (ContinuousOn (first axis) (ball center (radius / 4)) →
          EqOn representative (first axis) (ball center (radius / 4))) := by
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hconstantMem : MemLp (fun _point : SpatialPoint => sourceBound)
      6 (volume.restrict (ball center radius)) := memLp_const sourceBound
  let forcingBound := (eLpNorm (fun _point : SpatialPoint => sourceBound)
    6 (volume.restrict (ball center radius))).toReal
  obtain ⟨exponent, hexponent, constant, hconstant, hholder⟩ :=
    exists_uniform_inhomogeneous_axial_holder center radius lower size forcingBound
      hradius hlower hsize ENNReal.toReal_nonneg
  refine ⟨exponent, hexponent, constant, hconstant, ?_⟩
  intro function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
    hcoefficient hrange hsource hbound hequation hsizeBound
  have hsourceTop : MemLp scalarSource ∞ (volume.restrict (ball center radius)) :=
    memLp_top_of_bound hsource sourceBound (by simpa only [Real.norm_eq_abs] using hbound)
  have hsourceSix : MemLp scalarSource 6 (volume.restrict (ball center radius)) :=
    hsourceTop.mono_exponent le_top
  have hsourceNorm : (eLpNorm scalarSource 6 (volume.restrict (ball center radius))).toReal ≤ forcingBound := by
    apply ENNReal.toReal_mono hconstantMem.eLpNorm_lt_top.ne
    apply eLpNorm_mono_ae hsource
    filter_upwards [hbound] with point hpoint
    simpa only [Real.norm_eq_abs, abs_of_nonneg hsourceBound] using hpoint
  exact hholder function first second hfirst hsecond hfirstLp hsecondLp axis coefficient
    hcoefficient hrange scalarSource hsourceSix hsourceNorm hequation hsizeBound

end

end JSPPenrose.FixedAxis

#print axioms JSPPenrose.FixedAxis.exists_uniform_bounded_source_axial_holder
