import JSPPenrose.HorizonPatch
import JSPPenrose.SeamSecondDivision

/-! The positive-lapse horizon and smooth cancellation in the projected norm gradient. -/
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


open SchwarzschildGraph

lemma proj_smooth (hu : D.u D.p ≠ 0) :
    SmoothNear (D.proj D.N) D.p := by
  have hv := D.g_reg.self_of_nhds.continuousAt.eventually D.inv.eventually_nhds
  have hp := D.u_reg.self_of_nhds.continuousAt.eventually_ne hu
  unfold SmoothNear
  filter_upwards [hv,hp,D.g_reg,D.X_reg,D.u_reg,D.regular_N] with y hi hne hg hx hu hn
  have hd := hn.fderiv_right (m := ∞) (by simp)
  have he : ContDiffAt ℝ ∞ (fun z => (D.G z).inverse) y := hi.contDiffAt_map_inverse.comp y hg
  exact (he.clm_apply hd).sub (((hd.clm_apply hx).div (hu.pow 2) (pow_ne_zero 2 hne)).smul hx)

def sign (future : Bool) : ℝ := if future then 1 else -1

structure RegularBranch (m : ℝ) (future : Bool) : Prop where
  positive : 0 < D.u D.p
  transverse : 0 < fderiv ℝ D.N D.p D.A.e
  horizon : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 →
    D.N y = 0 ∧ fderiv ℝ D.N y = (2*kappa m*sign future) • D.G y (D.X y)

variable {D} {future : Bool}

lemma horizon_contraction (h : D.RegularBranch m future) :
    ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → fderiv ℝ D.N y (D.X y) =
      2*kappa m*sign future * (D.u y)^2 := by
  filter_upwards [h.horizon] with y hy
  intro hz
  obtain ⟨h0,h1⟩ := hy hz
  rw [h1,smul_apply,smul_eq_mul,← sub_eq_zero.mp h0]

lemma vanishing (h : D.RegularBranch m future) :
    ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.proj D.N y = 0 := by
  filter_upwards [h.horizon,horizon_contraction h,
    D.g_reg.self_of_nhds.continuousAt.eventually D.inv.eventually_nhds,
    D.u_reg.self_of_nhds.continuousAt.eventually_ne h.positive.ne'] with y hy h1 hi hu
  intro hz
  rw [proj,h1 hz,mul_div_cancel_right₀ _ (pow_ne_zero 2 hu),sub_eq_zero]
  apply hi.inverse_apply_eq.mpr
  rw [(hy hz).2,map_smul]

lemma regular_direction (h : D.RegularBranch m future) :
    ∃ W : SpatialPoint → SpatialPoint, SmoothNear W D.p ∧
      ∀ᶠ y in 𝓝 D.p, D.proj D.N y = D.N y • W y :=
  D.A.quotient D.face D.regular_N (h.horizon.mono fun _ h₁ h₂ => (h₁ h₂).1)
    h.transverse.ne' (D.proj_smooth h.positive.ne') (vanishing h)

lemma norm_signs (h : D.RegularBranch m future) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.N y ↔ 0 < D.A.t y :=
  D.A.signs D.face D.regular_N (h.horizon.mono fun _ h₁ h₂ => (h₁ h₂).1) h.transverse

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
