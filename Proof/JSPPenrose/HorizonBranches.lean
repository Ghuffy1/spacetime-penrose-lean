import JSPPenrose.HorizonStationaryTrace
import JSPPenrose.HorizonZeroJet

/-! Both sorts of horizon patch follow from the signed lapse and shift laws of the original data. -/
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

structure BoundaryLaws (D : Patch S) (m : ℝ) (future : Bool)
    (K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ) : Prop where
  trace : D.Traces K
  laws : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → ∃ ν, D.HorizonLaw K m future y ν
  lapse : 0 < D.u D.p ∨ ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.u y = 0

namespace BoundaryLaws
variable (B : D.BoundaryLaws m future K)
include B

lemma first (hu : 0 < D.u D.p) (hm : 0 < m) : D.RegularBranch m future := by
  have h0 : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.N y = 0 := by
    filter_upwards [B.laws] with y hy ht
    obtain ⟨ν,hν⟩ := hy ht
    exact hν.zero
  have hs := stationary_limit B.trace
  refine ⟨hu,?_,?_⟩
  · obtain ⟨ν,H⟩ := B.laws.self_of_nhds D.face
    have ht (v) (hv : D.A.t v = 0) := differential_tangent D.face
      (D.regular_N.self_of_nhds.differentiableAt (by simp)) h0 hv
    rw [face_linear H.normal.pointsIn ht D.A.e,D.A.unit,smul_eq_mul,
      H.normal_rate (hs.self_of_nhds D.face)
        (D.u_reg.self_of_nhds.differentiableAt (by simp))
        (D.g_reg.self_of_nhds.differentiableAt (by simp))
        (D.X_reg.self_of_nhds.differentiableAt (by simp))]
    exact mul_pos (one_div_pos.mpr H.normal.pointsIn) (by unfold kappa; positivity)
  filter_upwards [B.laws,hs,eventually_eventually_nhds.mpr h0,
    D.u_reg,D.g_reg,D.X_reg,D.regular_N] with y hy hh he hU hG hX hN
  intro hx
  obtain ⟨ν,H⟩ := hy hx
  exact ⟨H.zero,H.jet (hh hx) hx he (hU.differentiableAt (by simp))
    (hG.differentiableAt (by simp)) (hX.differentiableAt (by simp))
    (hN.differentiableAt (by simp))⟩

lemma second_face (hm : 0 < m) (hu : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.u y = 0) :
    D.Bifurcate := by
  have h0 : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.X y = 0 := by
    filter_upwards [B.laws,hu] with y hy hz ht
    obtain ⟨ν,H⟩ := hy ht
    rw [H.shift,hz ht,mul_zero,zero_smul]
  obtain ⟨ν,H⟩ := B.laws.self_of_nhds D.face
  refine ⟨zero_rate hm H D.face hu (D.u_reg.self_of_nhds.differentiableAt (by simp)),?_⟩
  filter_upwards [hu,eventually_eventually_nhds.mpr h0,stationary_limit B.trace,B.laws,
    D.X_reg,D.g_reg.self_of_nhds.continuousAt.eventually D.inv.eventually_nhds,
    D.symmetric_limit] with y hy hj hs hl hX hi hg
  intro ht
  obtain ⟨w,hw⟩ := hl ht
  refine ⟨hy ht,hj.self_of_nhds ht,?_⟩
  rw [shift_vanishes hw.normal (hs ht) ht (hy ht) hj (hX.differentiableAt (by simp)) hi
    (hg ht),zero_apply]

theorem branches (hm : 0 < m) : (∃ f, D.RegularBranch m f) ∨ D.Bifurcate := by
  rcases B.lapse with h | h
  · exact Or.inl ⟨future,B.first h hm⟩
  exact Or.inr (B.second_face hm h)

end BoundaryLaws
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
