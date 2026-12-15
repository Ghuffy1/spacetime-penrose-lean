import JSPPenrose.HorizonSignedJet

/-! At a zero-lapse face the entire first shift derivative vanishes by the Killing equation. -/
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

open ContinuousLinearMap
variable {K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ}

lemma shift_vanishes {ν : SpatialPoint} (hn : D.FaceNormal z ν)
    (hs : D.StationaryAt K z)
    (hz : D.A.t z = 0) (hu : D.u z = 0)
    (h0 : ∀ᶠ y in 𝓝 z, D.A.t y = 0 → D.X y = 0)
    (hX : DifferentiableAt ℝ D.X z) (hi : (D.G z).IsInvertible)
    (hg : ∀ v w, D.G z v w = D.G z w v) :
    fderiv ℝ D.X z = 0 := by
  have ht (v) (hv : D.A.t v = 0) := differential_tangent hz hX h0 hv
  have h (w : SpatialPoint) : D.G z (fderiv ℝ D.X z ν) w +
      D.G z ν (fderiv ℝ D.X z w) = 0 := by
    have he := hs ν w
    rw [lieDerivative,hu,h0.self_of_nhds hz,map_zero] at he
    simpa using he
  have hv : D.G z ν (fderiv ℝ D.X z ν) = 0 := by
    have he := h ν
    rw [hg _ ν] at he
    linarith only [he]
  have hν : fderiv ℝ D.X z ν = 0 := by
    apply hi.injective
    rw [map_zero]
    ext w
    have he := h w
    rw [face_linear hn.pointsIn ht w,map_smul,hv,smul_zero,add_zero] at he
    exact he
  ext w
  rw [face_linear hn.pointsIn ht w,hν,smul_zero,zero_apply]

lemma zero_rate (hm : 0 < m) {ν : SpatialPoint} (H : D.HorizonLaw K m future z ν)
    (hz : D.A.t z = 0) (h0 : ∀ᶠ y in 𝓝 z, D.A.t y = 0 → D.u y = 0)
    (hu : DifferentiableAt ℝ D.u z) :
    0 < fderiv ℝ D.u z D.A.e := by
  have ht (v) (hv : D.A.t v = 0) := differential_tangent hz hu h0 hv
  have he := H.gravity
  rw [h0.self_of_nhds hz,mul_zero,zero_mul,add_zero] at he
  rw [face_linear H.normal.pointsIn ht D.A.e,D.A.unit,smul_eq_mul,he]
  exact mul_pos (one_div_pos.mpr H.normal.pointsIn) (by unfold kappa; positivity)

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
