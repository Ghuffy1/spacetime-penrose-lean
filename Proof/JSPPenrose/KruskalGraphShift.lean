import JSPPenrose.KruskalGenerator
import JSPPenrose.KruskalPullback

/-! The inner product with the ambient Killing field reproduces the original shift covector. -/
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {L T : E → ℝ} {A : E → SpatialPoint} {U : E → Space}
theorem generator_curve (hm : 0 < m) (hl : 0 < L x) (hs : L x ^ 2 < 1)
    (hL : DifferentiableAt ℝ L x) (hT : DifferentiableAt ℝ T x)
    (hA : DifferentiableAt ℝ A x) (hU : DifferentiableAt ℝ U x)
    (he : U =ᶠ[𝓝 x] fun z => event m (L z) (T z) (A z)) (v : E) :
    bil m (L x ^ 2) (generator m (U x)) (fderiv ℝ U x v) =
      -L x^2 * fderiv ℝ T x v := by
  have hh := rate_deriv m (L := fun r => L (x + r • v)) (s := 0) (by simpa using hl)
    (by simpa using hs) (line_deriv hL v) (line_deriv hT v) (line_deriv hA v)
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun r : ℝ => x + r • v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hu := (line_deriv hU v).unique (hh.congr_of_eventuallyEq (ht.eventually he))
  simp only [zero_smul,add_zero] at hu
  rw [hu,he.self_of_nhds,generator_rate hm hs]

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

lemma tangent_shift (hm : 0 < m) (hz : D.Admissible z)
    (hg : DifferentiableAt ℝ g z) (he : g =ᶠ[𝓝 z] (coords F) ∘ D.j) (v : SpatialPoint) :
    bil m (P.s (D.j z)) (generator m (g z)) (fderiv ℝ g z v) = D.G z (D.X z) v := by
  have hL := contMDiffAt_iff_contDiffAt.mp ((P.regular _).comp z hz.1)
  have hT := contMDiffAt_iff_contDiffAt.mp ((F.time_smooth _).comp z hz.1)
  have hA := contMDiffAt_iff_contDiffAt.mp ((C.angle_smooth hm _).comp z hz.1)
  have hid : g =ᶠ[𝓝 z] fun y => event m (P.L (D.j y)) (F.H₀ (D.j y)) (C.angle (D.j y)) := by
    filter_upwards [he] with y hy
    exact hy.trans (event_eq hm (P.positive _) (P.bounds _).2 _ _)
  have h0 := generator_curve (L := P.L ∘ D.j) hm (P.positive (D.j z)) (P.bounds (D.j z)).2
    (hL.differentiableAt (by simp)) (hT.differentiableAt (by simp))
    (hA.differentiableAt (by simp)) hg hid v
  rw [D.one_deriv hz (F.time_smooth _),F.time_differential] at h0
  change bil m (P.s (D.j z)) _ _ = _ at h0
  rw [hz.2.2.2.2,hz.2.2.2.1,h0]
  change -(P.s (D.j z)) * (-(P.s (D.j z))⁻¹ * _) = _
  field_simp [(P.bounds (D.j z)).1.ne']

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
