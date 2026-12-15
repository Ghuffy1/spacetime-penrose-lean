import JSPPenrose.BrayNullOrbit

/-! Smoothness on both sides follows from the local translation law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullAtlas
open Function
local notation "E" => SpatialPoint
local notation "Iₓ" => (𝓡∂ 3)
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "Lin" => SpatialPoint →L[ℝ] SpatialPoint
variable {e : AsymptoticEnd X} {c b : SmoothCoordinateChart X}
  {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
  {s t r : ℝ} {p q : X} {u v w y z : SpatialPoint}

namespace Access
variable [T2Space X] [ConnectedSpace X] (H : Access α r) (h : Wide α) (p : X)

lemma forward : ContMDiff Iₑ Iₓ ∞ (H.equiv h p) := by
  intro v
  let x := H.act v p
  obtain ⟨c,hc,hx,ht⟩ := H.room x
  let F := fun z : E => c.chart x + (z - v)
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hy : F v ∈ c.chart.target := by simpa [F] using c.chart.map_source hx
  have hh := (c.inverse_smooth.contMDiffAt
    (c.chart.open_target.mem_nhds hy)).comp v hf.contMDiff.contMDiffAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds v H.positive] with z hz
  have hd : ‖z-v‖ < r := by rwa [← dist_eq_norm]
  change H.act z p = travel c x (z-v)
  rw [← H.local_action hc hx ht hd]
  change H.act z p = H.act (z-v) (H.act v p)
  rw [← H.add,add_sub_cancel]

lemma backward_at (x : X) : ContMDiffAt Iₓ Iₑ ∞ (H.equiv h p).symm x ∧
    mfderiv Iₓ Iₑ (H.equiv h p).symm x = α x := by
  obtain ⟨c,hc,hx,ht⟩ := H.room x
  let v := (H.equiv h p).symm x
  have he : H.act v p = x := (H.equiv h p).apply_symm_apply x
  let F : E → E := fun z => z + (v - c.chart x)
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ E) (c.chart x) :=
    (hasFDerivAt_id _).add_const _
  have hh : (H.equiv h p).symm =ᶠ[𝓝 x] F ∘ c.chart := by
    filter_upwards [H.local_domain hc hx ht] with y hy
    apply (H.equiv h p).injective
    rw [Equiv.apply_symm_apply,Function.comp_apply,H.equiv_apply]
    rw [show F (c.chart y) = v + (c.chart y - c.chart x) by unfold F; abel,H.add,he,hy]
  have hm := c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hx)
  refine ⟨(hf.contMDiff.contMDiffAt.comp x hm).congr_of_eventuallyEq hh,?_⟩
  rw [hh.mfderiv_eq,mfderiv_comp x hd.differentiableAt.mdifferentiableAt
    (hm.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,hd.fderiv,hc x hx]
  rfl

def coordinates : X ≃ₘ⟮Iₓ,Iₑ⟯ E where
  toEquiv := (H.equiv h p).symm
  contMDiff_toFun := fun x => (H.backward_at h p x).1
  contMDiff_invFun := H.forward h p

lemma differential (x : X) : mfderiv Iₓ Iₑ (H.coordinates h p) x = α x :=
  (H.backward_at h p x).2

end Access

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

