import JSPPenrose.TwistFirstJet

/-! The regular horizon bound directly on the original manifold. -/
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

lemma boundary_near (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    {P : X → Prop} (he : ∀ᶠ z in 𝓝 p, P (Y.map z)) :
    ∀ᶠ x in 𝓝 (Y.map p), x ∈ (𝓡∂ 3).boundary X → P x := by
  apply eventually_nhdsWithin_iff.mp
  rw [← cover,nhdsWithin,← map_comap,
    ← Y.smoothEmbedding.isEmbedding.isInducing.nhds_eq_comap,eventually_map]
  exact he

lemma boundary_mem (cover : Set.range Y.map = (𝓡∂ 3).boundary X) (p : T) :
    Y.map p ∈ (𝓡∂ 3).boundary X := by rw [← cover]; exact ⟨p,rfl⟩

lemma flat_pair (d : SmoothInitialData X) (hv : Regular V) (hw : Regular W)
    (h0 : V x = 0) (h1 : W x = 0) : FlatJet (pair d V W) x := by
  refine ⟨by simp [pair,h0],?_⟩
  ext v
  rw [derivative_pair hv hw,h1,h0,map_zero,map_zero,zero_apply,zero_apply,add_zero]

include H L

theorem positive_bound (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (hm : 0 < m) (hu : 0 < R.u (Y.map p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (Y.map p), defect R x ≤ C := by
  let f := pair d (projected R) (current R)
  have he : ∀ᶠ y in 𝓝 (Y.map p), y ∈ (𝓡∂ 3).boundary X → FlatJet f y :=
    boundary_near cover (Eventually.of_forall fun z =>
      flat_pair d (projected_reg R) (current_reg R) (projected_zero H L z) (current_zero H L z))
  have hd : δ R.N (Y.map p) ≠ 0 := by
    intro hz
    have hh := boundary_rate H L p
    rw [hz,zero_apply] at hh
    exact (show 0 < 2 * R.u (Y.map p) * kappa m by unfold kappa; positivity).ne hh
  obtain ⟨C,hC,hc⟩ := face_control (boundary_mem cover p) (R.regular _) hd
    (boundary_near cover (Eventually.of_forall (boundary_norm L)))
    (Eventually.of_forall (pair_reg d (projected_reg R) (current_reg R))) he
  let b := R.u (Y.map p)/2
  have hb : 0 < b := half_pos hu
  refine ⟨2*C/b,by positivity,?_⟩
  filter_upwards [hc,R.lapse.continuous.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hu))] with y hy hby
  change b < R.u y at hby
  by_cases hn : R.N y = 0
  · simp only [defect,hn,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero]
    positivity
  have hk := H.project (current R y)
  rw [d.metric.symm y (R.Y y),H.orthogonal,mul_zero,add_zero] at hk
  have ha := congrArg abs hk
  rw [abs_mul,abs_of_pos (hb.trans hby),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ha
  rw [defect,div_le_div_iff₀ (sq_pos_of_ne_zero hn) hb]
  have hl := mul_le_mul_of_nonneg_left hby.le (abs_nonneg (δ R.N y (current R y)))
  change |d.metric.inner y (projected R y) (current R y)| ≤ C * R.N y ^ 2 at hy
  linarith only [hl,ha,hy]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
