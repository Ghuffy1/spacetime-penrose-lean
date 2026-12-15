import JSPPenrose.AMOuterPunctureChart
import JSPPenrose.LocalCoordinateIntegral

/-! Sharp first-order estimates for the squared radius using the normalized inverse metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open RestCorrection Robinson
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

def square (x : V) : ℝ := ‖x‖^2

theorem square_partial (i : SpatialIndex) (x : V) :
    partialDerivative i square x = 2*x i := by
  have he : square = fun y => 2 * quadraticRadius y := funext fun y => by
    simp only [square,quadraticRadius]
    ring
  rw [he,← quadraticRadius_partial i x,partialDerivative,partialDerivative,
    ((hasFDerivAt_quadraticRadius x).const_mul 2).fderiv,(hasFDerivAt_quadraticRadius x).fderiv]
  rfl

theorem square_second (i j : SpatialIndex) (x : V) :
    partialDerivative i (partialDerivative j square) x = 2 * (1:CovariantTensor) i j := by
  have he : partialDerivative j square = fun x => (2:ℝ) * partialDerivative j quadraticRadius x := by
    ext x
    rw [square_partial,quadraticRadius_partial]
  have hd : DifferentiableAt ℝ (partialDerivative j quadraticRadius) x := by
    rw [show partialDerivative j quadraticRadius = fun x => x j from funext (quadraticRadius_partial j)]
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt
  rw [he,← quadraticRadius_second_partial i j x,partialDerivative,partialDerivative,
    (hd.hasFDerivAt.const_mul 2).fderiv]
  rfl

theorem error_bound (A : V →L[ℝ] V) (h : ‖A - 1‖ ≤ 1/40) (x : V) :
    |⟪A x,x⟫ - ‖x‖^2| ≤ 1/40 * ‖x‖^2 := by
  have he : ⟪(A - 1) x,x⟫ = ⟪A x,x⟫ - ‖x‖^2 := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      inner_sub_left,real_inner_self_eq_norm_sq]
  rw [← he]
  calc
    _ ≤ ‖(A-1) x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A-1‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right ((A-1).le_opNorm x) (norm_nonneg _)
    _ ≤ (1/40 * ‖x‖) * ‖x‖ := by gcongr
    _ = _ := by ring

theorem matrix_cont : Continuous (Elliptic.matrixCLM : CovariantTensor → V →L[ℝ] V) :=
  (Matrix.toEuclideanCLM (n:=SpatialIndex) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

variable (B : Seed d c g)
include B

theorem Seed.square : (g ∘ c.chart.symm) =ᶠ[𝓝 (0:V)] square := B.radius

theorem Seed.principal :
    ∀ᶠ x in 𝓝 (0:V), ‖coordinatePrincipal (c.metricInCoordinates d) x - 1‖ ≤ 1/40 := by
  have hc : ContinuousAt (coordinatePrincipal (c.metricInCoordinates d)) 0 :=
    matrix_cont.continuousAt.comp (contDiffAt_tensor_inverse
      (c.metricInCoordinates_contDiffAt d B.center) (by simp [B.normal])).continuousAt
  have hz : coordinatePrincipal (c.metricInCoordinates d) 0 = 1 := by
    simp [coordinatePrincipal,Elliptic.matrixCLM,B.normal]
  exact ((hc.sub continuousAt_const).norm.eventually
    (gt_mem_nhds (show ‖coordinatePrincipal (c.metricInCoordinates d) 0 - 1‖ < 1/40
      by rw [hz];norm_num))).mono fun _ h => le_of_lt h

theorem Seed.coercive :
    ∀ᶠ x in 𝓝 (0:V), ∀ v, (1/2 : ℝ) * ‖v‖^2 ≤
      ⟪v,Elliptic.matrixCLM (c.metricInCoordinates d x) v⟫ := by
  have hc : ContinuousAt (fun x => Elliptic.matrixCLM (c.metricInCoordinates d x)) 0 :=
    matrix_cont.continuousAt.comp (c.metricInCoordinates_contDiffAt d B.center).continuousAt
  have hz : Elliptic.matrixCLM (c.metricInCoordinates d 0) = 1 := by
    simp [Elliptic.matrixCLM,B.normal]
  filter_upwards [(hc.sub continuousAt_const).norm.eventually
    (gt_mem_nhds (show ‖Elliptic.matrixCLM (c.metricInCoordinates d 0) - 1‖ < 1/2
      by rw [hz];norm_num))] with x hx
  intro v
  rw [real_inner_comm]
  exact (quadratic_bounds_of_norm_sub_one _ (le_of_lt hx) v).1

theorem Seed.speed :
    ∀ᶠ x in 𝓝 (0:V), 39/10 * g (c.chart.symm x) ≤ (spd d g (c.chart.symm x))^2 ∧
      (spd d g (c.chart.symm x))^2 ≤ 41/10 * g (c.chart.symm x) := by
  filter_upwards [B.principal,c.chart.open_target.eventually_mem B.center,
    B.radius,B.square.fderiv (𝕜:=ℝ)] with x hx ht hr hd
  have hgrad : _root_.gradient (g ∘ c.chart.symm) x = (2:ℝ) • x := by
    ext i
    rw [gradient_coordinate_apply,partialDerivative,hd]
    exact square_partial i x
  have hf := B.smooth.mdifferentiable (by simp) (c.chart.symm x)
  rw [hr,spd,d.tangentNorm_sq,c.gradient_pairing_coordinates_at d g g ht hf hf,hgrad,
    map_smul,real_inner_smul_left,real_inner_smul_right]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (error_bound _ hx x)
  constructor <;> linarith

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
