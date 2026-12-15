import JSPPenrose.HorizonRegularSource
import JSPPenrose.SeamVelocity

/-! Transport of the angles and the finite part of the time function to either regular branch. -/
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

def Extends {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : Patch S)
    (f : M → Y) (a : SpatialPoint → Y) :=
  SmoothNear a D.p ∧ ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → a y = f (D.j y)

lemma regular_extension (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hr : D.RegularBranch m future) :
    (∃ a, D.Extends C.angle a) ∧ (∃ b, D.Extends (F.remainder future) b) := by
  obtain ⟨W,hW,he⟩ := regular_direction hr
  obtain ⟨b,hb,hb'⟩ := regular_source h.mass hr
  have hs := norm_signs hr
  have h0 := (hr.horizon.self_of_nhds D.face).1
  have ha : ContinuousAt (D.speed m) D.p :=
    continuousAt_const.mul ((continuousAt_const.sub D.regular_N.self_of_nhds.continuousAt).pow 4)
  have hp : 0 < D.speed m D.p := by
    have hm := h.mass
    rw [speed,h0]
    unfold kappa
    norm_num
    positivity
  have hk : ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y →
      fderiv ℝ D.N y (W y) = D.speed m y ∧
      fderiv ℝ (C.angle ∘ D.j) y (W y) = 0 ∧
      fderiv ℝ (F.remainder future ∘ D.j) y (W y) = b y := by
    filter_upwards [he,hb',hs,side_derivs (D := D) F h future] with y he' hb'' hs' hd
    intro hy
    obtain ⟨h₁,h₂,h₃⟩ := hd hy
    have hn := (hs'.mpr hy).ne'
    rw [he',map_smul,smul_eq_mul] at h₁
    rw [he',map_smul] at h₂
    rw [he',map_smul,smul_eq_mul,hb''] at h₃
    exact ⟨mul_left_cancel₀ hn h₁,(smul_eq_zero.mp h₂).resolve_left hn,mul_left_cancel₀ hn h₃⟩
  constructor
  · refine face_transport (f := C.angle ∘ D.j) D.A D.face hW D.regular_N h0 hs ha hp
      (b := fun _ => (0 : SpatialPoint)) (Eventually.of_forall fun _ => contDiffAt_const) ?_
    filter_upwards [hk,D.chart] with y hky hj
    intro hy
    exact ⟨(hky hy).1,contMDiffAt_iff_contDiffAt.mp ((C.angle_smooth h.mass _).comp y
      (hj hy).1),(hky hy).2.1⟩
  · refine face_transport (f := F.remainder future ∘ D.j) D.A D.face hW D.regular_N h0 hs ha hp hb ?_
    filter_upwards [hk,D.chart] with y hky hj
    intro hy
    exact ⟨(hky hy).1,contMDiffAt_iff_contDiffAt.mp ((F.remainder_smooth future _).comp y
      (hj hy).1),(hky hy).2.2⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
