module

public import ActualGradientHolder

/-! Bounded inhomogeneous fixed-axis data control the same full gradient on a common interior ball. -/

@[expose] public section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal RealInnerProductSpace ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans CompactFlatHessian EllipticPdes.Embedding

private theorem vector_norm_le_three_components
    {region : Set SpatialPoint} (graph : H1amb region) (bound : ℝ) (hbound : 0 ≤ bound)
    (hcomponents : ∀ row : SpatialIndex, ‖graph row.succ‖ ≤ bound) :
    ‖vectorOfClasses (fun row => graph row.succ)‖ ≤ 3 * bound := by
  have hnorm : ‖vectorOfClasses (fun row => graph row.succ)‖ ^ 2 =
      ∑ row : SpatialIndex, ‖graph row.succ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, vectorOfClasses_inner]
    simp only [real_inner_self_eq_norm_sq]
  have hsum : (∑ row : SpatialIndex, ‖graph row.succ‖ ^ 2) ≤ 3 * bound ^ 2 := by
    calc
      _ ≤ ∑ _row : SpatialIndex, bound ^ 2 :=
        Finset.sum_le_sum fun row _ => (sq_le_sq₀ (norm_nonneg _) hbound).mpr (hcomponents row)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [norm_nonneg (vectorOfClasses (fun row => graph row.succ))]

theorem exists_uniform_fixed_axis_gradient_holder_from_weak_jets
    (center : SpatialPoint) (radius lower derivativeBound sourceBound : ℝ)
    (hradius : 0 < radius) (hlower : 0 < lower)
    (hderivativeBound : 0 ≤ derivativeBound) (hsourceBound : 0 ≤ sourceBound) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
      ∀ (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
      (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ),
      ContinuousOn function (ball center radius) →
      MemLp function 2 (volume.restrict (ball center radius)) →
      EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        function (EllipticPdes.Embedding.gradCLM first) volume →
      (∀ row, EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        (first row) (second row) volume) →
      ∀ hfirstLp : (∀ row, MemLp (first row) 2 (volume.restrict (ball center radius))),
      (∀ row column, MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict (ball center radius))) →
      (∀ i, ‖(hfirstLp i).toLp (first i)‖ ≤ derivativeBound) →
      ∀ (axis : SpatialIndex) (coefficient scalarSource : SpatialPoint → ℝ),
      AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        lower ≤ coefficient point ∧ coefficient point ≤ 1) →
      AEStronglyMeasurable scalarSource (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius), |scalarSource point| ≤ sourceBound) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        (∑ row, second row point (EuclideanSpace.single row 1)) +
          (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = scalarSource point) →
      ContDiffOn ℝ 1 function (ball center innerRadius) ∧
        HolderOnWith (Real.toNNReal constant) (Real.toNNReal exponent)
          (gradient function) (ball center innerRadius) := by
  obtain ⟨innerRadius, hinner, hinnerLt, exponent, hexponent, constant, hconstant, holder⟩ :=
    exists_uniform_inhomogeneous_fixed_axis_gradient_holder center radius lower derivativeBound
      (3 * derivativeBound) sourceBound hradius hlower hderivativeBound (by positivity) hsourceBound
  refine ⟨innerRadius, hinner, hinnerLt, exponent, hexponent, constant, hconstant, ?_⟩
  intro function first second hcontinuous hvalue hfirst hsecond hfirstLp hsecondLp hfirstBound
    axis coefficient source hcoeffMeas hcoeff hsourceMeas hsource hequation
  have hcoordinates (row : SpatialIndex) : LocallyIntegrableOn (first row) (ball center radius) volume := by
    simpa only [gradCLM_apply_single] using! (hfirst (EuclideanSpace.single row 1)).locallyIntegrableOn
  have hweakGrad : HasWeakGradOn (ball center radius) function first :=
    (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (hfirst (EuclideanSpace.single 0 1)).locallyIntegrableOn_fun hcoordinates).2 hfirst
  let graph : H1amb (ball center radius) := WithLp.toLp 2
    (Fin.cons (hvalue.toLp function) fun row => (hfirstLp row).toLp (first row))
  have hgraph : graph ∈ W12 (ball center radius) :=
    EllipticPdes.Extension.mem_W12_of_hasWeakGradOn hvalue hfirstLp hweakGrad
  have hgraphValue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] function := by
    simpa only [graph, PiLp.toLp_apply, Fin.cons_zero] using hvalue.coeFn_toLp
  have hgraphFirst (row : SpatialIndex) : (graph row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)] first row := by
    simpa only [graph, PiLp.toLp_apply, Fin.cons_succ] using (hfirstLp row).coeFn_toLp
  have hgradientNorm := vector_norm_le_three_components graph derivativeBound hderivativeBound
    (fun row => hfirstBound row)
  exact holder function first second hcontinuous hfirst hsecond hfirstLp hsecondLp graph hgraph
    hgraphValue hgraphFirst hgradientNorm axis coefficient source hcoeffMeas hcoeff hsourceMeas
    hsource hequation (hfirstBound axis)

end

end JSPPenrose.FixedAxis

#print axioms JSPPenrose.FixedAxis.exists_uniform_fixed_axis_gradient_holder_from_weak_jets
