import JSPPenrose.StripLabelProduct

/-! Use an open submanifold for the labels belonging to one component. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open TopologicalSpace
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    (V : Opens S) (h : Nonempty V)

def SurfaceLabel.ofOpen : SurfaceLabel V S := by
  let j := V.openPartialHomeomorphSubtypeCoe h
  refine ⟨j,rfl,contMDiff_subtype_val,?_⟩
  intro z hz
  have hv : z ∈ V := by
    exact (V.openPartialHomeomorphSubtypeCoe_target h).subset hz
  let x : V := ⟨z,hv⟩
  have hh : (fun t : V => j.symm t.val) = id := by
    funext t
    exact j.left_inv (mem_univ t)
  have ht : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun t : V => j.symm t.val) x :=
    hh.symm ▸ (contMDiffAt_id (x:=x))
  exact (contMDiffAt_subtype_iff (f:=j.symm) (x:=x) |>.mp ht).contMDiffWithinAt

theorem SurfaceLabel.ofOpen_target : (SurfaceLabel.ofOpen V h).j.target = V :=
  V.openPartialHomeomorphSubtypeCoe_target h

end JSPPenrose.FixedProfileJet.ExhaustionData
