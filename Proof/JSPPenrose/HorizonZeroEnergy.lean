import JSPPenrose.HorizonTested

/-! The lapse derivative and the energy at a bifurcation point, before calibration. -/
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

variable {a : SpatialPoint → ℝ} {Y : SpatialPoint → SpatialPoint} {ν : SpatialPoint}

lemma derivative_root (h : D.Factors a Y) :
    fderiv ℝ (D.root a Y) D.p = fderiv ℝ D.u D.p := by
  have hd : ContDiffAt ℝ ∞ (D.radicand a Y) D.p :=
    (h.ra.contDiffAt.pow 2).sub ((D.A.t.contDiff.contDiffAt.pow 2).mul
      ((D.g_reg.self_of_nhds.clm_apply h.rY.contDiffAt).clm_apply h.rY.contDiffAt))
  have hs := (hd.sqrt (radicand_pos h).self_of_nhds.ne').differentiableAt (by simp)
  have he : D.u =ᶠ[𝓝 D.p] fun y => D.A.t y * a y := h.time
  rw [he.fderiv_eq]
  change fderiv ℝ ((⇑D.A.t) * fun y => Real.sqrt (D.radicand a Y y)) D.p =
    fderiv ℝ (⇑D.A.t * a) D.p
  rw [(D.A.t.hasFDerivAt.mul hs.hasFDerivAt).fderiv,
    (D.A.t.hasFDerivAt.mul (h.ra.differentiable (by simp) D.p).hasFDerivAt).fderiv]
  simp [D.face,radicand,Real.sqrt_sq h.positive.le]

lemma zero_gradient (h : D.Factors a Y) (H : D.HorizonLaw K m future D.p ν)
    (hu : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.u y = 0) :
    fderiv ℝ (D.root a Y) D.p = kappa m • D.G D.p ν := by
  have ht (v) (hv : D.A.t v = 0) := differential_tangent D.face
    (D.u_reg.self_of_nhds.differentiableAt (by simp)) hu hv
  have hg := H.gravity
  rw [hu.self_of_nhds D.face,mul_zero,zero_mul,add_zero] at hg
  ext v
  rw [derivative_root h,face_linear H.normal.pointsIn ht v,hg,smul_apply,
    smul_eq_mul,smul_eq_mul,H.normal.value,mul_comm]

lemma zero_square (h : D.Factors a Y) (H : D.HorizonLaw K m future D.p ν)
    (hu : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.u y = 0) :
    fderiv ℝ (D.root a Y) D.p (D.zeroField a Y D.p) = (kappa m)^2 := by
  have he : (D.G D.p).inverse (fderiv ℝ (D.root a Y) D.p) = kappa m • ν := by
    apply D.inv.inverse_apply_eq.mpr
    rw [zero_gradient h H hu,map_smul]
  rw [zeroField,he,H.shift,hu.self_of_nhds D.face,mul_zero,zero_smul,smul_zero,add_zero,
    zero_gradient h H hu,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,H.normal.length]
  ring

lemma zero_energy (h : D.Factors a Y) (H : D.HorizonLaw K m future D.p ν)
    (hu : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.u y = 0) :
    Tendsto (P.W ∘ D.j) (𝓝[D.side] D.p) (𝓝 ((kappa m)^2)) := by
  have hd := ((smooth_root h).self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
  have hc := hd.clm_apply (zero_field_smooth h).self_of_nhds.continuousAt
  rw [← zero_square h H hu]
  apply hc.continuousWithinAt.tendsto.congr'
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [D.on_side,eventually_eventually_nhds.mpr (pull_root h),zero_identity h]
    with y hy hj h0 ht
  change 0 < D.A.t y at ht
  obtain ⟨hz,_,hi⟩ := hy ht
  have he : D.root a Y =ᶠ[𝓝 y] P.L ∘ D.j := by
    filter_upwards [hj,D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht)] with z hh hz'
    exact hh hz'
  have hp := D.along hz hi (P.regular _) he
  rw [(h0 ht).2,pulled_deriv hz (P.regular _) he,S.along_unique hp (S.along_lapse _),
    Static.V,P.L_self,Function.comp_apply]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
