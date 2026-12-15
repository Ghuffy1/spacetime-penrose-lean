import JSPPenrose.TwistZeroShift

/-! The lapse is transverse at a bifurcation face and controls metric and current factors. -/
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

variable (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
  (hm : 0 < m) (h0 : ∀ᶠ z in 𝓝 p, R.u (Y.map z) = 0)

include L cover hm h0


lemma lapse_control
    (hf : ∀ᶠ y in 𝓝 (Y.map p), ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f y)
    (he : ∀ᶠ z in 𝓝 p, FlatJet f (Y.map z)) : ControlledBy f R.u (Y.map p) := by
  have hd : δ R.u (Y.map p) ≠ 0 := by
    intro hz
    have hh := du_normal L h0.self_of_nhds
    rw [hz,zero_apply] at hh
    exact (show 0 < kappa m by unfold kappa; positivity).ne hh
  exact face_control (boundary_mem cover p) (R.lapse _) hd (boundary_near cover h0)
    hf (boundary_near cover he)

lemma flux_control (hv : ∀ᶠ y in 𝓝 (Y.map p), SmoothFieldAt V y) :
    ControlledBy (pair d (d.gradient R.N) (flux R V)) R.u (Y.map p) := by
  have hg (y : X) : SmoothFieldAt (d.gradient R.N) y := d.gradient_smooth (R.regular y)
  refine lapse_control L cover hm h0 (hv.mono fun y h => pair_local d (hg y) (flux_local R h)) ?_
  filter_upwards [h0, (Y.smoothEmbedding.contMDiff.continuous.tendsto p).eventually hv]
    with z hz h
  have hy := shift_vanish L hz
  refine flat_pair_local d (hg _) (flux_local R h) ?_ ?_
  · apply inner_zero d
    rw [d.gradient_pairing,derivative_N,hz,hy,mul_zero,zero_mul,map_zero,mul_zero,sub_zero]
  · simp only [flux_value,q,hy,hz,map_zero,zero_apply,smul_zero,zero_smul,sub_zero]

include H
lemma shift_control (hv : ∀ᶠ y in 𝓝 (Y.map p), SmoothFieldAt V y) :
    ControlledBy (pair d R.Y V) R.u (Y.map p) := by
  refine lapse_control L cover hm h0 (hv.mono fun y h => pair_local d (R.shift y) h) ?_
  filter_upwards [eventually_eventually_nhds.mpr h0,
    (Y.smoothEmbedding.contMDiff.continuous.tendsto p).eventually hv] with z hz h
  exact shift_flat H L hz h

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
