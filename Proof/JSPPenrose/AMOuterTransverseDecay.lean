import JSPPenrose.AMOuterTransverseShift
import JSPPenrose.AMOuterTransverseError

/-! Transverse Codazzi forces extra decay of the coordinate curl of the second fundamental form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

open scoped Develop.Instances RealInnerProductSpace Matrix.Norms.Elementwise
open Develop Asymptotics
local notation "𝓕" => cocompact SpatialPoint
local notation "B" => Develop.Form SpatialPoint
local notation "D" => fderiv ℝ
local notation "C" => e.toSmoothCoordinateChart
variable {ρ : ℝ} {w a b t : E}

open Transverse

theorem transverse_decay (hr : 1/2 < ρ)
    (hg : TensorDecay 2 ρ (fun x => e.metricInCoordinates d x - 1))
    (hk : TensorDecay 1 (ρ+1) (e.tensorInCoordinates d))
    (hy : Falloff (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) w)
    (hw : ‖w‖ = 1)
    (ht : ∀ x a b, d.metric.inner x (R.Y x) a = 0 → d.metric.inner x (R.Y x) b = 0 →
      ∀ c, d.secondFundamentalDerivative x a b c = d.secondFundamentalDerivative x b a c)
    (a b c : E) (ha : ⟪w,a⟫ = 0) (hb : ⟪w,b⟫ = 0) :
    (fun y => D (EndJet.tensorForm C d) y a b c - D (EndJet.tensorForm C d) y b a c) =O[𝓕]
      fun y => ‖y‖ ^ (-(5/2 + ρ)) := by
  have hd : e.HasRequiredDecay d := ⟨ρ,hr,hg,hk⟩
  have hp := product (show (1:ℝ)/2 + (ρ+2) = 5/2 + ρ by ring)
  have h1 := ((pair_rate hd hy ha).mul (codazzi_rate hd hk w b c)).congr' EventuallyEq.rfl hp
  have h2 := ((pair_rate hd hy hb).mul (codazzi_rate hd hk a w c)).congr' EventuallyEq.rfl hp
  have h3 : codazzi C d a b c =O[𝓕] powerOf (5/2+ρ) := by
    refine IsBigO.trans ?_ (h1.add h2)
    apply IsBigO.of_bound 2
    filter_upwards [pair_large hd hy hw,far_target e] with y hy' he
    have h4 : 0 < Transverse.pair C R w y := by linarith
    rw [← Transverse.projection C R he h4.ne' ht a b c,norm_mul,Real.norm_of_nonneg h4.le]
    nlinarith only [mul_le_mul_of_nonneg_right hy'.le (norm_nonneg (codazzi C d a b c y))]
  apply (h3.add (error_rate hd hk a b c)).congr' _ EventuallyEq.rfl
  filter_upwards [far_target e] with y he
  exact (curl_eq C d he a b c).symm

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
