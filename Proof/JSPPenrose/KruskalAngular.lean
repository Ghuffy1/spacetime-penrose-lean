import JSPPenrose.KruskalLie

/-! The graph tangents and the unit normal are tangent to the angular sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Kruskal
open SchwarzschildGraph
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
variable {m l t : ℝ}

open ContinuousLinearMap
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 125000
variable {s : ℝ} {x : Space}

variable {g : SpatialPoint → Space} {N : SpatialPoint → ℝ} {p : SpatialPoint}

lemma angle_orthogonal (hg : DifferentiableAt ℝ g p)
    (h : ∀ᶠ y in 𝓝 p, ‖(g y).2‖ = 1) (v : SpatialPoint) :
    inner ℝ (g p).2 (fderiv ℝ g p v).2 = 0 := by
  have hv := (rates (line_deriv hg v)).2.2
  have ht : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun r : ℝ => p + r • v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have he : (fun r : ℝ => inner ℝ (g (p+r • v)).2 (g (p+r • v)).2) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [ht.eventually h] with r hr
    rw [real_inner_self_eq_norm_sq,hr,one_pow]
  have hq := (hv.inner ℝ hv).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq he)
  simp only [zero_smul,add_zero] at hq
  rw [real_inner_comm (fderiv ℝ g p v).2] at hq
  rw [real_inner_comm]
  linarith only [hq]

end Robinson.Kruskal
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

lemma normal_angular {n : Space} (h : ∀ᶠ y in 𝓝 z, D.Matches m g y)
    (he : generator m (g z) = D.u z • n + fderiv ℝ g z (D.X z)) :
    inner ℝ (g z).2 n.2 = 0 := by
  have ht := h.self_of_nhds
  have ha := angle_orthogonal (ht.regular.differentiableAt (by simp))
    (h.mono fun _ hy => hy.sphere) (D.X z)
  have hj : inner ℝ (g z).2 (generator m (g z)).2 = 0 := inner_zero_right _
  rw [he,Prod.snd_add,show (D.u z • n).2 = D.u z • n.2 from rfl,
    inner_add_right,real_inner_smul_right,ha,add_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_left ht.lapse.ne'

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
