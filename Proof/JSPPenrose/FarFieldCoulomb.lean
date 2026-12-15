import JSPPenrose.FarFieldPolarDecay

/-! Decay through the Hessian of a scalar with a Coulomb tail. -/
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

lemma coulomb_hessian (hz : 3 < ‖z‖) :
    D (D coulomb) z = - (euclidean E).comp (D F z) := by
  have he : D coulomb =ᶠ[𝓝 z] -(euclidean E ∘ F) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact coulomb_force hy
  rw [he.fderiv_eq,fderiv_neg,fderiv_comp z (euclidean E).differentiableAt
    ((Mean.force_smooth 1).differentiable (by simp) z),(euclidean E).fderiv]

lemma coulomb_decay : DerivativeDecay 2 1 coulomb := by
  refine ⟨4,by norm_num,3,by norm_num,?_⟩
  intro n hn z hz
  have hp : 0 < ‖z‖ := by linarith
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,Real.rpow_neg hp.le,
      Real.rpow_one,coulomb_value hz.le,Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [norm_iteratedFDeriv_one,Nat.cast_one,Real.rpow_neg hp.le,
      Real.rpow_add hp,Real.rpow_one,coulomb_force hz,norm_neg]
    change ‖(InnerProductSpace.toDual ℝ E) (F z)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,force_val hz,← sq,inv_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  change ‖iteratedFDeriv ℝ (1+1) coulomb z‖ ≤ 4 * ‖z‖ ^ (-(1 + ((↑(1+1:ℕ)) : ℝ)))
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,
    coulomb_hessian hz,norm_neg,Nat.cast_add,Nat.cast_one,Real.rpow_neg hp.le,
    Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
  refine (opNorm_comp_le _ _).trans ?_
  have he : ‖euclidean E‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(InnerProductSpace.toDual ℝ E) v‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,one_mul]
  apply (mul_le_mul he (force_bound hz) (norm_nonneg _) zero_le_one).trans_eq
  rw [one_mul,inv_pow]
  ring

lemma scalar_decay (h : Scalar e f coulomb) :
    DerivativeDecay 2 1 (f ∘ e.chart.symm) := by
  obtain ⟨r,hr⟩ := (far _ h.infinity).exists
  exact coulomb_decay.congr_tail r fun z hz => (hr z hz.le).symm

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
