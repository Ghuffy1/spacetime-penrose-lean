import JSPPenrose.AMOuterPunctureSpeed
import JSPPenrose.ConnectionDecay

/-! The trace and every unit directional Hessian of the squared radius approach six and two respectively. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

namespace Puncture

private theorem at_sum {F : SpatialIndex → V → ℝ}
    (h : ∀ i ∈ (Finset.univ : Finset SpatialIndex), ContinuousAt (F i) x) :
    ContinuousAt (fun y => ∑ i, F i y) x :=
  tendsto_finsetSum _ h

variable (B : Seed d c g)
include B

theorem Seed.laplacian_center : d.laplacian g (c.chart.symm 0) = 6 := by
  rw [c.laplacian_eq_coordinates d g B.smooth B.center]
  unfold coordinateLaplacian JSPPenrose.tensorTrace
  simp_rw [coordinateHessian_eq_of_eventuallyEq _ B.square]
  norm_num [coordinateHessian,square_second,square_partial,B.normal,Matrix.one_apply]

theorem Seed.laplacian_near :
    ∀ᶠ x in 𝓝 (0:V), 59/10 ≤ d.laplacian g (c.chart.symm x) ∧
        d.laplacian g (c.chart.symm x) ≤ 61/10 := by
  have hc := (d.laplacian_smoothAt (B.smooth _)).continuousAt.comp
    (c.chart.continuousAt_symm B.center)
  have h : d.laplacian g (c.chart.symm 0) ∈ Ioo (59/10) (61/10) := by
    rw [B.laplacian_center]
    norm_num
  exact (hc.eventually (isOpen_Ioo.eventually_mem h)).mono fun _ h => ⟨h.1.le,h.2.le⟩

theorem Seed.hessian_error :
    ∀ᶠ x in 𝓝 (0:V), 18 * ‖coordinateHessian (c.metricInCoordinates d) Puncture.square x -
      (2:ℝ) • c.metricInCoordinates d x‖ ≤ 1/10 := by
  have hm := c.metricInCoordinates_contDiffAt d B.center
  have hd := (c.metricInCoordinates_posDef d B.center).det_pos.ne'
  have hc : ContinuousAt (coordinateHessian (c.metricInCoordinates d) Puncture.square) 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [coordinateHessian,square_second,square_partial]
    let F (k : SpatialIndex) (x : V) := coordinateChristoffel (c.metricInCoordinates d) x k i j * (2 * x k)
    have hf : ∀ k, ContinuousAt (F k) 0 := by
      intro k
      exact (contDiffAt_coordinateChristoffel hm hd k i j).continuousAt.mul
        ((continuousAt_const (y:=(2:ℝ))).mul (EuclideanSpace.proj (𝕜:=ℝ) k).continuous.continuousAt)
    exact (continuousAt_const (y:=(2:ℝ) * (1:CovariantTensor) i j)).sub
      (at_sum (x:=0) (F:=F) (fun k _ => hf k))
  have hz : coordinateHessian (c.metricInCoordinates d) Puncture.square 0 =
      (2:ℝ) • c.metricInCoordinates d 0 := by
    ext i j
    simp [coordinateHessian,square_second,square_partial,B.normal]
  have hh := (hc.sub ((continuousAt_const (y:=(2:ℝ))).smul hm.continuousAt)).norm
  have h := (continuousAt_const (y:=(18:ℝ))).mul hh
  have ht : 18 * ‖coordinateHessian (c.metricInCoordinates d) Puncture.square 0 -
      (2:ℝ) • c.metricInCoordinates d 0‖ < 1/10 := by
    rw [hz]
    norm_num
  exact h.eventually (ge_mem_nhds ht)

theorem Seed.hessian_near :
    ∀ᶠ x in 𝓝 (0:V), ∀ v : SpatialTangent (c.chart.symm x),
    d.metric.inner (c.chart.symm x) v v = 1 →
    19/10 ≤ d.hessianTensor g (c.chart.symm x) v v := by
  filter_upwards [B.hessian_error,B.coercive,c.chart.open_target.eventually_mem B.center,
    B.square.eventuallyEq_nhds] with x hx hc ht he
  intro v hv
  let E : IntrinsicTensorField X := fun p => d.hessianTensor g p - (2:ℝ) • d.metric.inner p
  have hm : c.tensorComponents E x = coordinateHessian (c.metricInCoordinates d) Puncture.square x -
      (2:ℝ) • c.metricInCoordinates d x := by
    ext i j
    change d.hessianTensor g (c.chart.symm x) (c.inverseDifferential x (spatialDirection i))
        (c.inverseDifferential x (spatialDirection j)) - 2 * c.metricInCoordinates d x i j = _
    rw [← c.coordinateVector_in_chart i ht,← c.coordinateVector_in_chart j ht,
      c.hessianTensor_eq_coordinates d g B.smooth i j ht,
      coordinateHessian_eq_of_eventuallyEq _ he]
    rfl
  have h := c.norm_tensor_unit_pairing_le d E ht hc v hv
  rw [hm] at h
  have h' : |d.hessianTensor g (c.chart.symm x) v v - 2| ≤ 1/10 := by
    simpa only [E,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hv,mul_one,Real.norm_eq_abs] using h.trans hx
  linarith only [(abs_le.mp h').1]

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
