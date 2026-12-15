import JSPPenrose.VariationEdgeNull
import JSPPenrose.ScalarMinimum

/-! A nonnegative quadratic test of the energy condition gives the differential identity on every active fiber. -/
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

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open ContinuousLinearMap

def quad (d : SmoothInitialData X) (V : SpatialVectorField X) (x : X) :=
  d.intrinsicEnergyDensity x * (1 + pair d V V x) + 2 * d.momentumCovector x (V x)

omit [T2Space X] in
lemma quad_nonnegative (hd : d.SatisfiesDominantEnergyCondition) (V : SpatialVectorField X)
    (x : X) : 0 ≤ quad d V x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have h := hd x
  change Real.sqrt (‖d.momentumCovector x‖^2) ≤ d.intrinsicEnergyDensity x at h
  rw [Real.sqrt_sq (norm_nonneg (d.momentumCovector x))] at h
  have he := d.intrinsicEnergyDensity_nonneg x (hd x)
  have hj := ((d.momentumCovector x).le_opNorm (V x)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [Real.norm_eq_abs] at hj
  have hh := (neg_le_abs _).trans hj
  have hp : pair d V V x = ‖V x‖ ^ 2 := by
    change inner ℝ (V x) (V x) = _
    exact real_inner_self_eq_norm_sq (V x)
  rw [quad,hp]
  linarith only [hh,mul_nonneg he (sq_nonneg (‖V x‖ - 1))]

namespace Ray
variable (z : Ray d) (hd : d.SatisfiesDominantEnergyCondition)
include hd

omit [T2Space X] in
lemma contraction (h : Regular V) (he : V z.base = z.v) (u : SpatialTangent z.base) :
    d.momentumCovector z.base u + d.intrinsicEnergyDensity z.base *
      d.metric.inner z.base z.v u = 0 := by
  let P : Potentials d := ⟨fun _ => 1,V,contMDiff_const,h⟩
  have hp : Saturated P z.base := by
    refine ⟨hd _,?_,?_⟩
    · simp only [Potentials.N,P,one_pow,he]
      exact sub_nonneg.mpr z.unit
    · simpa only [P,one_mul,he] using z.active
  simpa only [P,one_mul,he] using hp.pairing u

omit [T2Space X] in
lemma inactive_norm (h : Regular V) (he : V z.base = z.v) :
    pair d V V z.base = 1 ∨ d.intrinsicEnergyDensity z.base = 0 := by
  have hp := z.contraction hd h he z.v
  have hs : (pair d V V z.base - 1) * d.intrinsicEnergyDensity z.base = 0 := by
    rw [pair,he]
    linarith only [hp,z.active]
  simpa only [mul_eq_zero,sub_eq_zero] using hs

omit [T2Space X] in
lemma minimum (h : Regular V) (he : V z.base = z.v) : IsLocalMin (quad d V) z.base := by
  have hz : quad d V z.base = 0 := by
    rw [quad,he]
    rcases z.inactive_norm hd h he with ha | ha
    · rw [ha]
      linarith only [z.active]
    · linarith only [z.active,ha,congrArg (fun t => t * (1 + pair d V V z.base)) ha]
  exact Eventually.of_forall fun y => hz.trans_le (quad_nonnegative hd V y)

end Ray
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
