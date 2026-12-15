import JSPPenrose.HorizonFaceInward

/-! The stationary surface tests give the inward orientation and strict timelikeness on the adjacent inner side of the domain. -/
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

variable [T2Space X] [T2Space T] [CompactSpace T]
    {a b : T → ℝ} {Z : SurfaceVectorField T}
    (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a Z b)

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩


open Patch.Chart

include H L cover hm in
omit [T2Space X] [T2Space T] [CompactSpace T] in
lemma norm_lower (h0 : ∀ᶠ z in 𝓝 p, R.u (Y.map z) = 0) :
    ∀ᶠ y in 𝓝 (Y.map p), R.u y ^ 2 / 2 ≤ R.N y := by
  obtain ⟨⟨b,hb,he⟩,_⟩ := both_fourth H L cover hm h0
  have hs : ∀ᶠ y in 𝓝 (Y.map p), b * R.u y ^ 2 < 1/2 := by
    have hh : Continuous (fun y => b * R.u y ^ 2) := continuous_const.mul (R.lapse.continuous.pow 2)
    exact hh.continuousAt.eventually (gt_mem_nhds (by simp [h0.self_of_nhds]))
  filter_upwards [he,hs] with y hy hy'
  change |d.metric.inner y (R.Y y) (R.Y y)| ≤ _ at hy
  rw [Potentials.N]
  linarith only [(le_abs_self _).trans hy,mul_le_mul_of_nonneg_right hy'.le (sq_nonneg (R.u y))]

include H L cover hm hu h

lemma transverse (p : T) :
    ∃ g : X → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ᶠ q in 𝓝 p, g (Y.map q) = 0) ∧
      (∀ᶠ q in 𝓝 p, 0 < δ g (Y.map q) (n q)) ∧
      ∀ᶠ y in 𝓝 (Y.map p), 0 < g y → 0 < R.N y := by
  have hk : 0 < kappa m := by unfold kappa; positivity
  rcases h.dichotomy p with hp|hp
  · have hc : Continuous (R.u ∘ Y.map) := R.lapse.continuous.comp Y.smoothEmbedding.contMDiff.continuous
    refine ⟨R.N,R.regular,fun y => (H.active y).2.1,
      Eventually.of_forall (boundary_norm L),?_,Eventually.of_forall fun _ h => h⟩
    filter_upwards [(hc.tendsto p).eventually_const_lt hp] with y hy
    rw [boundary_rate H L]
    change 0 < R.u (Y.map y) at hy
    positivity
  refine ⟨R.u,R.lapse,?_,hp,?_,?_⟩
  · intro y
    by_cases hy : y ∈ (𝓡∂ 3).interior X
    · exact (hu y hy).le
    obtain ⟨z,rfl⟩ := face_of_exterior cover hy
    exact h.nonnegative z
  · filter_upwards [hp] with q hq
    rw [du_normal L (show R.u (Y.map q) = 0 from hq)]
    exact hk
  · filter_upwards [norm_lower H L cover hm (p := p) hp] with y hy
    exact fun h => (half_pos (sq_pos_of_pos h)).trans_le hy

theorem inward_side (p : T) :
    let c := extChartAt (𝓡∂ 3) (Y.map p)
    (∀ᶠ y in 𝓝 (Y.map p), 0 < A.t (c y) → 0 < R.N y) ∧
    ∀ᶠ q in 𝓝 p, 0 < A.t (Patch.diff c (Y.map q) (n q)) := by
  intro c
  obtain ⟨g,hg,hn,hz,hd,he⟩ := transverse H L cover hm hu h p
  have ht := orientation (boundary_mem cover p) hg (boundary_near cover hz)
    hn (n p) hd.self_of_nhds
  constructor
  · exact (ht.and he).mono fun _ h hp => h.2 (h.1.1 hp)
  have hc := Y.smoothEmbedding.contMDiff.continuous.tendsto p
  filter_upwards [hc.eventually ht,hd,hc.eventually
    (extChartAt_source_mem_nhds (I := 𝓡∂ 3) (Y.map p))] with q hq hq' hq''
  exact hq.2 ((edge hq'').mp (boundary_mem cover q)) _ hq'

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
