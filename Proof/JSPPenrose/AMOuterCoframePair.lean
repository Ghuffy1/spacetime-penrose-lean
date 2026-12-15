import JSPPenrose.AMOuterCoframe

/-! The Lorentz pairing of parallel axes is constant and is determined by their limiting data. -/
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

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

namespace ParallelAxis
variable (H : ParallelAxis e R u v) (J : ParallelAxis e T t w)

def lorentz (R T : Potentials d) : X → ℝ := pair d R.Y T.Y - R.u * T.u

lemma lapse_deriv (H : ParallelAxis e R u v) (z : SpatialTangent x) :
    ∂₃ R.u x z = -d.secondFundamentalForm x (R.Y x) z := by
  rw [← d.gradient_pairing,H.gradient,map_neg (d.metric.inner _),neg_apply,shape_pair]

include H J

lemma flat (x : X) : ∂₃ (lorentz R T) x = 0 := by
  have hr := (R.lapse x).mdifferentiableAt (by simp)
  have ht := (T.lapse x).mdifferentiableAt (by simp)
  have hp := (pair_reg d R.shift T.shift x).mdifferentiableAt (by simp)
  ext z
  rw [lorentz,mvfderiv_sub hp (hr.mul ht),sub_apply,derivative_pair R.shift T.shift z,
    H.connection,J.connection,mvfderiv_mul hr ht,add_apply,smul_apply,smul_apply,
    H.lapse_deriv,J.lapse_deriv,d.metric.symm _ (R.Y x)]
  simp only [map_neg,map_smul,neg_apply,smul_apply,smul_eq_mul,shape_pair,zero_apply,
    d.tensor_symmetric x z (R.Y x),d.tensor_symmetric x z (T.Y x)]
  ring

lemma at_end (hd : e.HasRequiredDecay d) :
    Tendsto (lorentz R T ∘ e.chart.symm) 𝓕 (𝓝 (⟪v,w⟫ - u*t)) := by
  have hm := limit_apply (limit_apply (form_rates hd).limit H.shift) J.shift
  apply (hm.sub (H.lapse.mul J.lapse)).congr'
  filter_upwards [far_target e] with y hy
  rw [form_at,e.toSmoothCoordinateChart.inverseDifferential_vectorInCoordinates _ hy,
    e.toSmoothCoordinateChart.inverseDifferential_vectorInCoordinates _ hy]
  rfl

theorem pairing [ConnectedSpace X] (hd : e.HasRequiredDecay d) (he : (𝓡∂ 3).boundary X = ∅)
    (x : X) : d.metric.inner x (R.Y x) (T.Y x) - R.u x * T.u x = ⟪v,w⟫ - u*t := by
  have hs : C∞ (lorentz R T) := (pair_reg d R.shift T.shift).sub (R.lapse.mul T.lapse)
  have hc := Null.locally_constant hs he (H.flat J)
  change lorentz R T x = _
  apply tendsto_nhds_unique _ (H.at_end J hd)
  apply (tendsto_const_nhds (x := lorentz R T x)).congr'
  exact Eventually.of_forall fun y => hc.apply_eq_of_preconnectedSpace x (e.chart.symm y)

end ParallelAxis

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
