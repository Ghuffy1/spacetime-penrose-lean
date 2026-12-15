import JSPPenrose.EndProfileRigidity

/-! The canonical inward normal measures exactly the prescribed surface gravity on every boundary component. -/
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




include H L cover hm hu h
open BoundaryPoint in
lemma canonical_normal (p : T) :
    d.boundaryUnitNormal.value ⟨Y.map p,boundary_mem cover p⟩ = n p := by
  let z : BoundaryPoint X := ⟨Y.map p,boundary_mem cover p⟩
  have hs := _root_.mem_chart_source (EuclideanHalfSpace 3) (Y.map p)
  have hn : Y.IsUnitNormalAt d p (d.unitGradient (BoundaryPoint.height z) (Y.map p)) := by
    apply d.unitGradient_isUnitNormalAt Y p (height_smoothAt z hs) (height_regular z hs)
    have ht := (Y.smoothEmbedding.contMDiff.continuous.tendsto p).eventually
      ((chartAt (EuclideanHalfSpace 3) z.val).open_source.mem_nhds hs)
    filter_upwards [ht] with q hq
    exact (height_on_boundary z ⟨Y.map q,boundary_mem cover q⟩ hq).trans
      (height_on_boundary z z hs).symm
  have hi := (inward_side H L cover hm hu h p).2.self_of_nhds
  apply Y.unitNormal_eq_of_nonneg_pairing d p hn (L.normal p)
  rw [d.unitGradient_pairing,BoundaryPoint.height_derivative z hs]
  exact mul_nonneg (inv_nonneg.mpr (d.tangentNorm_nonneg _ _)) hi.le

lemma electric_boundary (hx : x ∈ (𝓡∂ 3).boundary X) :
    d.boundaryNormalPairing (electric R) x = kappa m := by
  obtain ⟨p,rfl⟩ := (show x ∈ Set.range Y.map by rwa [cover])
  rw [boundaryNormalPairing,dite_eq_left hx,canonical_normal H L cover hm hu h p]
  exact boundary_force L p

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
