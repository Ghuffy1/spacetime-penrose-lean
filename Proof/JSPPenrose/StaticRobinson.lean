import JSPPenrose.StaticGreenTests
import JSPPenrose.ManifoldAEConstancy

/-! Derive the Robinson identity and the radial Hessian equation directly from static vacuum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M)

variable [SigmaCompactSpace M]

theorem flux : Flux P.region P.h.volume := by
  let : IsLocallyFiniteMeasure P.h.volume := P.h.volume_isLocallyFinite
  refine ⟨fun _ _ h h' hc => P.harmonic_flux h h' hc, ?_⟩
  intro T T' T'' h h' h'' hc
  have hc' := smooth_of_derivative h'' hc
  have hc₀ := smooth_of_derivative h' hc'
  obtain ⟨hi, hz⟩ := green P.h P.inside P.E (P.first T) P.E_smooth
    (P.first_reg hc₀) (P.first_compact h)
  obtain ⟨hi', hz'⟩ := green P.h P.inside P.L (P.second T T') P.regular
    ((P.beta_reg hc₀ hc').mul P.E_smooth) (P.second_compact h (h.derivative h'))
  have hleft := P.region.integrate_test P.h.volume h hc₀.continuous P.region.cU
  have hr := (h.derivative h').derivative h''
  have hright : Integrable (fun x =>
      (1 - P.region.s x) * T'' (P.region.s x) * P.region.Z x * P.region.H x) P.h.volume :=
    ((((continuous_const.sub P.region.cs).mul (hc.continuous.comp P.region.cs)).mul
      P.region.cZ).mul P.region.cH).integrable_of_hasCompactSupport
      (P.region.support hr fun x e => by simp [e])
  apply sub_eq_zero.mp
  rw [← integral_sub hleft hright, ← add_zero (0 : ℝ)]
  conv => rhs; lhs; rw [← hz]
  conv => rhs; rhs; rw [← hz']
  rw [← integral_add hi hi']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [P.green_first h', P.green_second h' h'' hc]
  exact (flux_algebra T T' T'' (P.Q x) (P.A x) (P.E x) (P.positive x) (P.d_pos x)).symm

theorem zero {k : ℝ} (hk : Endpoints P.region k) (x : M) : P.D x = 0 := by
  let : IsLocallyFiniteMeasure P.h.volume := P.h.volume_isLocallyFinite
  let : P.h.volume.IsOpenPosMeasure := P.h.volume_isOpenPosMeasure
  have hz := P.flux.defect_vanishes hk x
  change P.D x / (P.L x * P.d x ^ 3) = 0 at hz
  exact (div_eq_zero_iff.mp hz).resolve_right (mul_ne_zero
    (P.positive x).ne' (pow_ne_zero _ (P.d_pos x).ne'))

theorem hessian {k : ℝ} (hk : Endpoints P.region k) (x : M) (v w : SpatialTangent x) :
    P.h.hessianTensor P.L x v w =
      (2 * P.L x / P.d x) * (P.W x * P.h.metric.inner x v w -
        3 * mvfderiv (I := 𝓡∂ 3) P.L x v * mvfderiv (I := 𝓡∂ 3) P.L x w) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨P.h.metric.toRiemannianMetric⟩
  have hz := MetricContraction.normSq_eq_zero_iff _ |>.mp
    ((P.defect_norm x).symm.trans (P.zero hk x))
  have he := congrArg (fun B : SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ => B v w) hz
  open ContinuousLinearMap in
    simp only [correction, sub_apply, add_apply, smul_apply, smul_eq_mul,
      rank_apply, zero_apply] at he
  rw [real_inner_comm (P.V x) v,real_inner_comm (P.V x) w, ← real_inner_self_eq_norm_sq] at he
  rw [P.L_deriv, P.L_deriv, P.W_eq]
  change P.h.hessianTensor P.L x v w + 6*(P.L x/P.d x) *
    (P.h.metric.inner x (P.V x) v * P.h.metric.inner x (P.V x) w) -
    2 * (P.L x/P.d x) * P.h.metric.inner x (P.V x) (P.V x) *
    P.h.metric.inner x v w = 0 at he
  rw [mul_div_assoc]
  linarith only [he]

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
