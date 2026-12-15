import JSPPenrose.TwistRegularAt

/-! The stationary shift has zero covariant derivative on any open zero-lapse face. -/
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

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

include L
lemma shift_vanish (h : R.u (Y.map p) = 0) : R.Y (Y.map p) = 0 := by
  rw [L.shift,h,mul_zero,zero_smul]

lemma du_normal (h : R.u (Y.map p) = 0) : δ R.u (Y.map p) (n p) = kappa m := by
  have hh := L.gravity p
  rwa [Potentials.force,shift_vanish L h,map_zero,zero_apply,add_zero] at hh

lemma shift_normal (h : ∀ᶠ z in 𝓝 p, R.u (Y.map z) = 0)
    (v w : SpatialTangent (Y.map p)) :
    d.metric.inner (Y.map p) (d.connection R.Y (Y.map p) v) w =
      d.metric.inner (Y.map p) (n p) v *
      d.metric.inner (Y.map p) (d.connection R.Y (Y.map p) (n p)) w := by
  let Z := extend SpatialPoint w
  have hz : SmoothFieldAt Z (Y.map p) :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint w (k := ∞)
  have he : ∀ᶠ z in 𝓝 p, pair d R.Y Z (Y.map z) = 0 := by
    filter_upwards [h] with z hs
    rw [pair,shift_vanish L hs,map_zero,zero_apply]
  have hh := normal_differential (n := n) (L.normal p) (pair_local d (R.shift _) hz) he v
  have hw : Z (Y.map p) = w := by simp [Z]
  simpa only [derivative_local (R.shift _) hz,hw,shift_vanish L h.self_of_nhds,
    map_zero,zero_apply,add_zero] using hh

include H

lemma shift_parallel (h : ∀ᶠ z in 𝓝 p, R.u (Y.map z) = 0)
    (v : SpatialTangent (Y.map p)) : d.connection R.Y (Y.map p) v = 0 := by
  have hs (a b : SpatialTangent (Y.map p)) :
      d.metric.inner (Y.map p) (d.connection R.Y (Y.map p) a) b +
      d.metric.inner (Y.map p) (d.connection R.Y (Y.map p) b) a = 0 := by
    have hh := H.first (Y.map p) a b
    rwa [d.metric.symm _ a,h.self_of_nhds,mul_zero,zero_mul,add_zero] at hh
  have hz : d.metric.inner (Y.map p) (d.connection R.Y (Y.map p) (n p)) (n p) = 0 :=
    by linarith only [hs (n p) (n p)]
  have hh (b : SpatialTangent (Y.map p)) :
      d.metric.inner (Y.map p) (d.connection R.Y (Y.map p) (n p)) b = 0 := by
    have hi := hs (n p) b
    rwa [shift_normal L h b (n p),hz,mul_zero,add_zero] at hi
  apply inner_zero d
  rw [shift_normal L h v,hh,mul_zero]

theorem shift_flat (h : ∀ᶠ z in 𝓝 p, R.u (Y.map z) = 0)
    (hv : SmoothFieldAt V (Y.map p)) : FlatJet (pair d R.Y V) (Y.map p) := by
  have hy := shift_vanish L h.self_of_nhds
  refine ⟨by simp [pair,hy],?_⟩
  ext v
  rw [derivative_local (R.shift _) hv,shift_parallel H L h,hy,map_zero,zero_apply,zero_apply,add_zero,zero_apply]

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
