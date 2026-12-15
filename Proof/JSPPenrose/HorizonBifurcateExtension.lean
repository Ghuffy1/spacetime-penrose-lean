import JSPPenrose.HorizonBifurcateSource

/-! One-sided extension of the angles and graph time at a bifurcation face. -/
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

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

lemma bifurcate_extension (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hr : D.Bifurcate) :
    (∃ a, D.Extends C.angle a) ∧ (∃ b, D.Extends F.H₀ b) := by
  obtain ⟨a,Y,hf⟩ := factors hr
  have h0 : D.root a Y D.p = 0 := by simp [root,D.face]
  have hs := root_side hf
  have hN : D.N D.p = 0 := by rw [← (square_root hf).self_of_nhds,h0]; norm_num
  have ha : ContinuousAt (D.zeroSpeed m) D.p :=
    continuousAt_const.mul ((continuousAt_const.sub D.regular_N.self_of_nhds.continuousAt).pow 4)
  have hp : 0 < D.zeroSpeed m D.p := by
    have hm := h.mass
    rw [zeroSpeed,hN]
    norm_num
    positivity
  have hk := zero_side_derivs F h hf
  have hW := zero_field_smooth hf
  have ht := smooth_root hf
  constructor
  · refine face_transport (f := C.angle ∘ D.j) D.A D.face hW ht h0 hs ha hp
      (b := fun _ => (0 : SpatialPoint)) (Eventually.of_forall fun _ => contDiffAt_const) ?_
    filter_upwards [hk,D.chart] with y hky hj
    intro hy
    exact ⟨(hky hy).1,contMDiffAt_iff_contDiffAt.mp ((C.angle_smooth h.mass _).comp y
      (hj hy).1),(hky hy).2.1⟩
  · refine face_transport (f := F.H₀ ∘ D.j) D.A D.face hW ht h0 hs ha hp (zero_source_smooth hf) ?_
    filter_upwards [hk,D.chart] with y hky hj
    intro hy
    exact ⟨(hky hy).1,contMDiffAt_iff_contDiffAt.mp ((F.time_smooth _).comp y
      (hj hy).1),(hky hy).2.2⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
