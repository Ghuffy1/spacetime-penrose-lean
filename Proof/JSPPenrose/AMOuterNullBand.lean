import JSPPenrose.AMOuterNullScaled

/-! Uniform control of the gauge-corrected error on distant annular bands. -/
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

namespace Null

open scoped Develop.Instances

def constantPair (d : SmoothInitialData X) : Potentials d where
  u := fun _ => 1
  Y := 0
  lapse := contMDiff_const
  shift := Bundle.contMDiff_zeroSection ℝ (SpatialTangent : X → Type _)

lemma constant_limit (d : SmoothInitialData X) :
    Tendsto (constantPair d).N (cocompact X) (𝓝 1) := by
  have h : (constantPair d).N = fun _ => 1 := by
    funext x
    simp [Potentials.N,constantPair]
  rw [h]
  exact tendsto_const_nhds

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

def corrected (R : Potentials d) (f : X → ℝ) := weighted R - flux R (d.gradient f)

lemma flux_band (hd : e.HasRequiredDecay d) (h : SmallFlux e R ℓ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L in atTop, Plateau e (constantPair d) (L/4) → ∀ x,
      |∂₃ (testAt e L) x (corrected R (gaugeAt e (L/4) ℓ) x)| ≤ allowance e L δ x := by
  obtain ⟨B,hB,hb⟩ := radial_slope (e := e)
  filter_upwards [far_enough hd (h (δ/B) (by positivity))] with L he
  intro A x
  have hL : 0 < L := by linarith [A.positive]
  have T := A.inc (show L/4 ≤ L by linarith)
  by_cases hx : x ∈ band e L
  · obtain ⟨hs,hx',_⟩ := in_band T.far hx
    let v := d.gradient (gaugeAt e (L/4) ℓ) x
    have hv : fixedDual e d ℓ v := fun w =>
      (d.gradient_pairing _ _ w).trans (A.linear ℓ hs (by linarith) w)
    let W := weighted R x - q R x v
    have hk := he x hx v hv
    have hg := hb L hL x hs W
    have hu := mul_le_mul_of_nonneg_left hg (sq_nonneg ‖e.chart x‖)
    rw [allowance,indicator_of_mem hx,le_div_iff₀ (by positivity : 0 < L^3),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hx' 3) (abs_nonneg _))
    rw [le_div_iff₀ hB] at hk
    change ‖e.chart x‖ ^ 2 * ‖push e.toSmoothCoordinateChart x W‖ * B ≤ δ at hk
    change ‖e.chart x‖ ^ 3 * |∂₃ (testAt e L) x W| ≤ δ
    linarith only [hu,hk]
  rw [T.off_band hx,zero_apply,abs_zero,allowance,indicator_of_notMem hx]

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
