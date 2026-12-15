import JSPPenrose.DustResidual

/-! Pointwise cancellation of the regularized normal response on the active set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Dust
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
open ContinuousLinearMap
variable {ε : ℝ} {u v : SpatialTangent x}
local notation "μ" => d.intrinsicEnergyDensity
local notation "J" => d.momentumCovector

variable (hd : d.SatisfiesDominantEnergyCondition)
local notation "j" => current d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "L" => d.tangentNorm

variable (d) in
def divergence (ε : ℝ) (x : X) (v : SpatialTangent x) :=
  (d.vectorDivergence j x * J x v + d.metric.inner x (d.connection j x (j x)) v) / (μ x + ε) -
    δ μ x (j x) * J x v / (μ x + ε)^2

variable (d) in
def time (f : X → ℝ) (ε : ℝ) (x : X) :=
  f x * (d.vectorDivergence j x - tau d x * μ x - K x (j x) (j x) / (μ x + ε)) +
    2 * J x (d.gradient f x)

variable (d) in
def space (f : X → ℝ) (ε : ℝ) (x : X) (v : SpatialTangent x) :=
  f x * (divergence d ε x v - tau d x * J x v) +
    J x (d.gradient f x) * J x v / (μ x + ε) + μ x * δ f x v

variable (d) in
def linear (f : X → ℝ) (ε : ℝ) (z : Ray d) :=
  let x := z.base
  time d f ε x + space d f ε x z.v - f x * J x (shape d x z.v)

lemma combine (a b m t s k g ε : ℝ) (hp : 0 < m + ε) :
    (s * (a - t*m - (-m*k)/(m+ε)) + 2*g) +
      (s * ((a * -m + -b)/(m+ε) - b * -m / (m+ε)^2 - t * -m) +
        g * -m / (m+ε) + -g) - s*k =
      ε / (m+ε) * (s * (a - b/(m+ε) - k) + g) := by
  field_simp
  ring

include hd
lemma cancel (he : 0 < ε) (z : Ray d) (hi : z.base ∈ (𝓡∂ 3).interior X) (f : X → ℝ) :
    linear d f ε z = ε / (μ z.base + ε) * remainder d f ε z := by
  have hJ : J z.base z.v = - μ z.base := by linarith only [z.active]
  have hK : K z.base (j z.base) (j z.base) = - μ z.base * J z.base (shape d z.base z.v) := by
    rw [← current_pair,d.metric.symm,shape_pair]
    exact congrArg (fun v => K z.base v (j z.base)) (current_active hd z) |>.trans
      (by rw [map_smul,smul_apply,smul_eq_mul])
  have hf : μ z.base * δ f z.base z.v = - J z.base (d.gradient f z.base) := by
    rw [← current_pair,current_active hd z,map_smul,smul_apply,smul_eq_mul,d.metric.symm,
      d.gradient_pairing,neg_mul,neg_neg]
  simp only [linear,time,space,divergence,remainder,hJ,hK,hf,
    current_active_derivative hd z hi]
  exact combine _ _ _ _ _ _ _ _ (weighted hd he _)

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
