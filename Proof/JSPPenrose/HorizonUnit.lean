import JSPPenrose.KruskalPullback

/-! Normalization of an extended angle on both sides of the horizon. -/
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

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {a : SpatialPoint → SpatialPoint}

theorem normalized_angle (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hr : (∃ f, D.RegularBranch m f) ∨ D.Bifurcate) :
    ∃ a, D.Extends C.angle a ∧ ∀ᶠ y in 𝓝 D.p, ‖a y‖ = 1 := by
  obtain ⟨g,⟨hg,he⟩,hz⟩ := kruskal_extension F h hr
  let a := fun y => (g y).2
  have hu : ‖a D.p‖ = 1 := hz.2.2.2
  have hne : ∀ᶠ y in 𝓝 D.p, a y ≠ 0 :=
    (hg.self_of_nhds.snd.continuousAt.eventually_ne (show a D.p ≠ 0 by
      intro hh; rw [hh,norm_zero] at hu; exact zero_ne_one hu))
  refine ⟨fun y => ‖a y‖⁻¹ • a y,⟨?_,?_⟩,?_⟩
  · filter_upwards [hg,hne] with y hy hn
    have hs : ContDiffAt ℝ ∞ a y := hy.snd
    exact ((hs.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hs
  · filter_upwards [he] with y hy
    intro ht
    have ha : a y = C.angle (D.j y) := congrArg Prod.snd (hy ht)
    rw [ha,C.unit h.mass,inv_one,one_smul]
  filter_upwards [hne] with y hy
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma norm_zero_at_patch (hr : (∃ f, D.RegularBranch m f) ∨ D.Bifurcate) : D.N D.p = 0 := by
  rcases hr with ⟨f,hf⟩ | hz
  · exact (hf.horizon.self_of_nhds D.face).1
  obtain ⟨h₁,h₂,_⟩ := hz.horizon.self_of_nhds D.face
  simp [N,h₁,h₂]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
