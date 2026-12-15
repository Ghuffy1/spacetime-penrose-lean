import JSPPenrose.TwistChart

/-! Factor the normal differential when the lapse vanishes on a whole face. -/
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

variable {a : SpatialPoint → ℝ} {Y : SpatialPoint → SpatialPoint}

def angularSize (D : Patch S) (Y : SpatialPoint → SpatialPoint) (y : SpatialPoint) :=
  D.G y (Y y) (Y y)

def angularRate (D : Patch S) (Y : SpatialPoint → SpatialPoint) (y : SpatialPoint) :=
  (4 * D.angularSize Y y) • D.A.t + D.A.t y • fderiv ℝ (D.angularSize Y) y

def scaledRate (D : Patch S) (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint)
    (y : SpatialPoint) :=
  (2 * a y) • fderiv ℝ D.u y - D.A.t y ^ 2 • D.angularRate Y y

def scaledGrad (D : Patch S) (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint)
    (y : SpatialPoint) :=
  (D.G y).inverse (D.scaledRate a Y y)

namespace Factors
variable (h : D.Factors a Y)
include h

lemma angular_smooth : SmoothNear (D.angularSize Y) D.p := by
  unfold SmoothNear
  filter_upwards [D.g_reg] with y hg
  exact (hg.clm_apply h.rY.contDiffAt).clm_apply h.rY.contDiffAt

lemma angular_cont : ContinuousAt (D.angularRate Y) D.p := by
  have hs := h.angular_smooth.self_of_nhds
  exact ((continuousAt_const.mul hs.continuousAt).smul continuousAt_const).add
    (D.A.t.continuous.continuousAt.smul (hs.fderiv_right (m := ∞) (by simp)).continuousAt)

lemma scaled_cont : ContinuousAt (D.scaledRate a Y) D.p :=
  ((continuousAt_const.mul h.ra.continuous.continuousAt).smul
    (D.u_reg.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt).sub
      ((D.A.t.continuous.continuousAt.pow 2).smul h.angular_cont)

lemma grad_cont : ContinuousAt (D.scaledGrad a Y) D.p :=
  (D.inv.contDiffAt_map_inverse.comp D.p D.g_reg.self_of_nhds).continuousAt.clm_apply
    h.scaled_cont

lemma expand_N : ∀ᶠ y in 𝓝 D.p,
    D.N y = D.u y ^ 2 - D.A.t y ^ 4 * D.angularSize Y y := by
  filter_upwards [h.shift] with y hy
  rw [N,hy,angularSize]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

lemma norm_factor : ∀ᶠ y in 𝓝 D.p, D.N y = D.A.t y ^ 2 * D.radicand a Y y := by
  filter_upwards [h.time,h.expand_N] with y hu hy
  rw [hy,hu,radicand,angularSize]
  ring

lemma rate : ∀ᶠ y in 𝓝 D.p, fderiv ℝ D.N y = D.A.t y • D.scaledRate a Y y := by
  filter_upwards [eventually_eventually_nhds.mpr h.expand_N,h.angular_smooth,D.u_reg,h.time]
    with y he hk hu ht
  have he' : D.N =ᶠ[𝓝 y] (fun z => D.u z ^ 2) - (fun z => D.A.t z ^ 4) * D.angularSize Y := he
  have hf := (hu.differentiableAt (by simp)).hasFDerivAt
  have hg := (hk.differentiableAt (by simp)).hasFDerivAt
  rw [he'.fderiv_eq,((hf.pow 2).sub ((D.A.t.hasFDerivAt.pow 4).mul hg)).fderiv]
  ext v
  simp only [scaledRate,angularRate,smul_apply,sub_apply,add_apply,smul_eq_mul,ht]
  norm_num
  ring

lemma grad : ∀ᶠ y in 𝓝 D.p, D.normalGrad y = D.A.t y • D.scaledGrad a Y y := by
  filter_upwards [h.rate] with y hy
  rw [normalGrad,hy,map_smul,scaledGrad]

end Factors
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
