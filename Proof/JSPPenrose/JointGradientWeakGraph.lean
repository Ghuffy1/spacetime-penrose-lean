module

public import JSPPenrose.LocalVectorWeakChain
public import JSPPenrose.EllipticCoordinateOperator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import EllipticPdes.Embedding.WeakGradient

/-! The position and actual gradient form a joint weak graph. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Topology
open EllipticPdes EllipticPdes.Embedding

private theorem linear_comp {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {measure : Measure E} [measure.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J]
    {region : Opens E} {u : E → F} {G : E → E →L[ℝ] F}
    (hweak : HasWeakFDerivOn region u G measure) (linear : F →L[ℝ] J) :
    HasWeakFDerivOn region (linear ∘ u) (fun point => linear.comp (G point)) measure := by
  intro direction
  have h := hweak direction
  refine hasWeakLineDerivOn_iff.mpr
    ⟨linear.locallyIntegrableOn_comp h.locallyIntegrableOn_fun,
      linear.locallyIntegrableOn_comp h.locallyIntegrableOn, ?_⟩
  intro test htest hcompact hsupport
  have hleft := h.locallyIntegrableOn_fun.integrable_smul_of_tsupport_subset
    ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hcompact.fderiv_apply (𝕜 := ℝ) direction)
    ((tsupport_fderiv_apply_subset ℝ direction).trans hsupport)
  have hright := h.locallyIntegrableOn.integrable_smul_of_tsupport_subset
    htest.continuous hcompact hsupport
  calc
    _ = linear (∫ point, fderiv ℝ test point direction • u point ∂measure) := by
      simpa only [Function.comp_apply, map_smul] using linear.integral_comp_comm hleft
    _ = linear (-∫ point, test point • G point direction ∂measure) :=
      congrArg linear (h.integral_eq htest hcompact hsupport)
    _ = _ := by
      rw [map_neg]
      congr 1
      simpa only [map_smul, ContinuousLinearMap.comp_apply] using
        (linear.integral_comp_comm hright).symm

private theorem pair_weak {region : Opens SpatialPoint}
    {first second : SpatialPoint → SpatialPoint}
    {firstDerivative secondDerivative : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    (hfirst : HasWeakFDerivOn region first firstDerivative volume)
    (hsecond : HasWeakFDerivOn region second secondDerivative volume) :
    HasWeakFDerivOn region (fun point => (first point, second point))
      (fun point => (firstDerivative point).prod (secondDerivative point)) volume := by
  let left : SpatialPoint →L[ℝ] SpatialPoint × SpatialPoint :=
    (ContinuousLinearMap.id ℝ SpatialPoint).prod 0
  let right : SpatialPoint →L[ℝ] SpatialPoint × SpatialPoint :=
    (0 : SpatialPoint →L[ℝ] SpatialPoint).prod (ContinuousLinearMap.id ℝ SpatialPoint)
  have h := (linear_comp hfirst left).add (linear_comp hsecond right)
  convert h using 1
  · funext point
    apply Prod.ext <;> simp [left, right]
  · funext point
    ext vector <;> simp [left, right]

theorem joint_gradient_hasWeakFDerivOn (region : Opens SpatialPoint)
    (scalar : SpatialPoint → ℝ)
    (rows : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hrows : ∀ index, HasWeakFDerivOn region
      (fun point => gradient scalar point index) (rows index) volume) :
    HasWeakFDerivOn region (fun point => (point, gradient scalar point))
      (fun point => (ContinuousLinearMap.id ℝ SpatialPoint).prod
        (∑ index : SpatialIndex, (rows index point).smulRight (spatialDirection index))) volume := by
  let embedding (index : SpatialIndex) : ℝ →L[ℝ] SpatialPoint :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (spatialDirection index)
  have hsum := HasWeakFDerivOn.sum (Finset.univ : Finset SpatialIndex)
    (fun index _ => linear_comp (hrows index) (embedding index))
  have hgradient : HasWeakFDerivOn region (gradient scalar)
      (fun point => ∑ index : SpatialIndex, (rows index point).smulRight (spatialDirection index)) volume := by
    convert hsum using 1
    · funext point
      ext index
      simp [embedding, spatialDirection, EuclideanSpace.single, Pi.single_apply, Finset.sum_ite_eq']
    · funext point
      ext vector index
      simp [embedding, spatialDirection, EuclideanSpace.single, PiLp.single_apply]
  have hposition : HasWeakFDerivOn region (fun point : SpatialPoint => point)
      (fun _ => ContinuousLinearMap.id ℝ SpatialPoint) volume := by
    change HasWeakFDerivOn region (id : SpatialPoint → SpatialPoint) _ volume
    have hid : fderiv ℝ (id : SpatialPoint → SpatialPoint) = fun _ => ContinuousLinearMap.id ℝ SpatialPoint :=
      funext fun x => (hasFDerivAt_id x).fderiv
    simpa only [hid] using hasWeakFDerivOn_fderiv
      (Ω := region) (μ := volume) (u := (id : SpatialPoint → SpatialPoint)) contDiffOn_id
  exact pair_weak hposition hgradient

end

end JSPPenrose.VectorWeakChain
