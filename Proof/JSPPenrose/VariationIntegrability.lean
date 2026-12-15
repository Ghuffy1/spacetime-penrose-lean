import JSPPenrose.VariationWeightedMass

/-! The normalized shift is an active ray wherever the lapse is positive, so all bounded active tests pair integrably. -/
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


namespace Interior
variable (H : Interior w M R)
include H

lemma zero_shift (hu : R.u x = 0) : R.Y x = 0 := by
  have hc := H.causal x
  rw [Potentials.N,hu,zero_pow (by decide : 2 ≠ 0),zero_sub] at hc
  by_contra hn
  exact (d.metric.pos x (R.Y x) hn).not_ge (neg_nonneg.mp hc)

lemma scaled (hu : 0 < R.u x) :
    ∃ z : Ray d, R.u x * w x * sample d w a p (some z) = pairing R a p x := by
  let v : SpatialTangent x := (R.u x)⁻¹ • R.Y x
  have hv : R.u x • v = R.Y x := smul_inv_smul₀ hu.ne' _
  have hc := H.causal x
  have hs := H.saturated x
  rw [Potentials.N,← hv,map_smul (d.metric.inner x) (R.u x) v,smul_apply,smul_eq_mul,
    map_smul (d.metric.inner x v) (R.u x) v,smul_eq_mul] at hc
  rw [← hv,map_smul,smul_eq_mul] at hs
  have h₁ : d.metric.inner x v v ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
    linarith only [hc]
  have h₂ : d.intrinsicEnergyDensity x + d.momentumCovector x v = 0 := by
    apply mul_left_cancel₀ hu.ne'
    linarith only [hs]
  refine ⟨⟨x,v,h₁,h₂⟩,?_⟩
  change R.u x * w x * (1 * (a x + p x v) / w x) = _
  rw [one_mul,mul_assoc,mul_div_cancel₀ _ (H.weight x).ne',pairing,← hv,
    map_smul (p x) (R.u x) v,smul_eq_mul,mul_add]

theorem integrable (e : AsymptoticEnd X) (hw : C∞ w) (ha : C∞ a) (hp : smoothCovector p)
    (hb : Bdd (sample d w a p)) : Integrable (pairing R a p) d.volume := by
  obtain ⟨C,hC⟩ := hb
  apply ((H.weighted e hw).mul_const C).mono'
    (continuous_pairing R ha hp).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs]
  rcases (H.lapse x).eq_or_lt with he|hu
  · rw [pairing,← he,H.zero_shift he.symm,map_zero,zero_mul,zero_add,abs_zero,zero_mul,zero_mul]
  obtain ⟨z,hz⟩ := H.scaled (a := a) (p := p) hu
  rw [← hz,abs_mul,abs_of_pos (mul_pos hu (H.weight x))]
  exact mul_le_mul_of_nonneg_left (hC _) (mul_pos hu (H.weight x)).le

theorem complete (e : AsymptoticEnd X) (hw : C∞ w) (A : Adjoint R) (hz : ZeroLaw M w)
    (ha : C∞ a) (hp : smoothCovector p) (hb : Bdd (sample d w a p))
    (hs : SmallEnd (sample d w a p)) :
    Integrable (pairing R a p) d.volume ∧ M.L (sample d w a p) = ∫ x, pairing R a p x ∂d.volume := by
  have hi := H.integrable e hw ha hp hb
  exact ⟨hi,(H.fullPair e A hw.continuous hz).law _ _ ha hp hb hs hi⟩

end Interior
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
