import JSPPenrose.FarFieldMargin

/-! Linearity of the scalar constraint source on the asymptotic chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {f g : X → ℝ}
open AsymptoticEnd SmoothInitialData
local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

variable {Z : Dyads X} (h : Dyads.Matches e d Z p)
local notation "𝑫" => Z.family d

open Moments.Feasible
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "χ" => e.chart.symm
local notation "μ" => SmoothInitialData.intrinsicEnergyDensity
local notation "ν" => SmoothInitialData.intrinsicMomentumNormSq
variable {a : ℝ}

lemma elliptic_sum (M : TensorField) {u v : E → ℝ} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) (a c : ℝ) :
    coordinateLaplacian M (fun y => a*u y + c*v y) z =
      a * coordinateLaplacian M u z + c * coordinateLaplacian M v z := by
  let R := coordinatePrincipal M
  let B := fun y => coordinateLaplacianDrift M y - (0 : E)
  let O := Elliptic.nondivOperator R B (fun _ => 0)
  have hO (u : E → ℝ) (h : ContDiffAt ℝ 2 u z) : O u z = -coordinateLaplacian M u z := by
    simpa only [O,R,B,map_zero,sub_zero] using
      coordinateLaplacian_eq_ellipticOperator M (fun _ => 0) u z h
  have ha : O (fun y => a*u y) z = a * O u z := by
    simpa only [O,zero_add,Elliptic.nondivOperator_const,zero_mul] using
      Elliptic.nondivOperator_add_smul R B (fun _ => 0)
        (u:=fun _ => 0) contDiffAt_const hu a
  have hh : O (fun y => a*u y + c*v y) z = O (fun y => a*u y) z + c * O v z :=
    Elliptic.nondivOperator_add_smul R B _ (contDiffAt_const.mul hu) hv c
  rw [ha,hO _ ((contDiffAt_const.mul hu).add (contDiffAt_const.mul hv)),hO _ hu,hO _ hv] at hh
  linear_combination -hh

lemma laplace_sum (d : SmoothInitialData X) (hf : C∞ f) (hg : C∞ g)
    (hz : z ∈ e.chart.target) (a c : ℝ) :
    d.laplacian (fun y => a*f y + c*g y) (χ z) =
      a * d.laplacian f (χ z) + c * d.laplacian g (χ z) := by
  rw [e.laplacian_eq_coordinates d (fun y => a*f y + c*g y) ((contMDiff_const.mul hf).add (contMDiff_const.mul hg)) hz,
    e.laplacian_eq_coordinates _ _ hf hz,e.laplacian_eq_coordinates _ _ hg hz]
  exact elliptic_sum _ ((𝐶.scalar_contDiffAt _ hf hz).of_le (by simp))
    ((𝐶.scalar_contDiffAt _ hg hz).of_le (by simp)) a c

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
