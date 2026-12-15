import JSPPenrose.TwistRadialSlope
import JSPPenrose.TwistDeparture

/-! Convert little-oh decay of the corrected twist field to a uniform annular bound. -/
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

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000



open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

variable {ℓ : Develop.Dual SpatialPoint}

def fixedDual (e : AsymptoticEnd X) (d : SmoothInitialData X) (ℓ : Develop.Dual SpatialPoint)
    {x : X} (v : SpatialTangent x) : Prop :=
  ∀ w, d.metric.inner x v w = ℓ (push e.toSmoothCoordinateChart x w)

def shifted (R : Potentials d) {x : X} (v : SpatialTangent x) :=
  (R.N x)⁻¹ • R.Y x - v

def FluxDecay (e : AsymptoticEnd X) (R : Potentials d) (ℓ : Develop.Dual SpatialPoint) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x in cocompact X, ∀ v : SpatialTangent x, fixedDual e d ℓ v →
    ‖e.chart x‖ ^ 2 * ‖push e.toSmoothCoordinateChart x (q R x (shifted R v))‖ ≤ δ

lemma q_shifted (R : Potentials d) (v : SpatialTangent x) :
    q R x (shifted R v) = (R.N x)⁻¹ • current R x - q R x v := by
  rw [shifted,current,flux_value]
  simp only [q,map_sub,map_smul,smul_eq_mul,sub_smul,mul_smul,smul_sub]
  rw [smul_comm (R.u x) (R.N x)⁻¹]
  abel

lemma outer_eq (R : Potentials d) (η f : X → ℝ) (x : X) :
    outer R η x - correction R η f x =
      mvfderiv (I := 𝓡∂ 3) η x (q R x (shifted R (d.gradient f x))) := by
  rw [q_shifted,map_sub,map_smul,smul_eq_mul,outer,correction,flux_value,div_eq_inv_mul]

lemma far_enough [T2Space X] (hd : e.HasRequiredDecay d) {P : X → Prop}
    (he : ∀ᶠ x in cocompact X, P x) :
    ∀ᶠ L in atTop, ∀ x ∈ band e L, P x := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp he
  filter_upwards [within_large e hd hK,eventually_gt_atTop e.radius] with L hl hr
  intro x hx
  have hx' := in_band hr hx
  exact h fun hk => hx'.2.1.not_gt (hl hk hx'.1)

def allowance (e : AsymptoticEnd X) (L δ : ℝ) :=
  (band e L).indicator (fun _ => δ / L^3)

theorem flux_band [T2Space X] (hd : e.HasRequiredDecay d) (h : FluxDecay e R ℓ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L in atTop, Plateau e R (L/4) → ∀ x,
      |outer R (testAt e L) x - correction R (testAt e L) (gaugeAt e (L/4) ℓ) x| ≤
        allowance e L δ x := by
  obtain ⟨B,hB,hb⟩ := radial_slope (e := e)
  filter_upwards [far_enough hd (h (δ/B) (by positivity))] with L he
  intro A x
  have hL : 0 < L := by linarith [A.positive]
  have T := A.inc (show L/4 ≤ L by linarith)
  rw [outer_eq]
  by_cases hx : x ∈ band e L
  · obtain ⟨hs,hx',_⟩ := in_band T.far hx
    let v := d.gradient (gaugeAt e (L/4) ℓ) x
    have hv : fixedDual e d ℓ v := fun w =>
      (d.gradient_pairing _ _ w).trans (A.linear ℓ hs (by linarith) w)
    let W := q R x (shifted R v)
    have hk := he x hx v hv
    have hg := hb L hL x hs W
    have hu := mul_le_mul_of_nonneg_left hg (sq_nonneg ‖e.chart x‖)
    rw [allowance,indicator_of_mem hx,le_div_iff₀ (by positivity : 0 < L^3),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hx' 3) (abs_nonneg _))
    rw [le_div_iff₀ hB] at hk
    change ‖e.chart x‖ ^ 2 * ‖push e.toSmoothCoordinateChart x W‖ * B ≤ δ at hk
    change ‖e.chart x‖ ^ 3 * |mvfderiv (I := 𝓡∂ 3) (testAt e L) x W| ≤ δ
    linarith only [hu,hk]
  rw [T.off_band hx,zero_apply,abs_zero,allowance,indicator_of_notMem hx]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
