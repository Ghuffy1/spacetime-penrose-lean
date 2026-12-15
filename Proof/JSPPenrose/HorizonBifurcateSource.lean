import JSPPenrose.HorizonBifurcate
import JSPPenrose.HorizonRegularExtension

/-! The regular transverse direction and time equation in a chart through the bifurcation sphere. -/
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

def zeroSource (D : Patch S) (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint)
    (y : SpatialPoint) := -fderiv ℝ (D.root a Y) y (Y y) / (a y)^2

def zeroField (D : Patch S) (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint)
    (y : SpatialPoint) :=
  (D.G y).inverse (fderiv ℝ (D.root a Y) y) + D.zeroSource a Y y • D.X y

def zeroSpeed (D : Patch S) (m : ℝ) (y : SpatialPoint) :=
  (1/(4*m))^2 * (1 - D.N y)^4

variable {a : SpatialPoint → ℝ} {Y : SpatialPoint → SpatialPoint}

lemma zero_source_smooth (h : D.Factors a Y) : SmoothNear (D.zeroSource a Y) D.p := by
  unfold SmoothNear
  filter_upwards [smooth_root h,h.ra.continuous.continuousAt.eventually_ne h.positive.ne']
    with y ht ha
  have hd := ht.fderiv_right (m := ∞) (by simp)
  exact (hd.clm_apply h.rY.contDiffAt).neg.div (h.ra.contDiffAt.pow 2) (pow_ne_zero 2 ha)

lemma zero_field_smooth (h : D.Factors a Y) : SmoothNear (D.zeroField a Y) D.p := by
  unfold SmoothNear
  filter_upwards [D.g_reg,D.g_reg.self_of_nhds.continuousAt.eventually D.inv.eventually_nhds,
    smooth_root h,zero_source_smooth h,D.X_reg] with y hg hi ht hb hx
  have hd : ContDiffAt ℝ ∞ (fun z => (D.G z).inverse) y := hi.contDiffAt_map_inverse.comp y hg
  exact (hd.clm_apply (ht.fderiv_right (m := ∞) (by simp))).add (hb.smul hx)

lemma zero_identity (h : D.Factors a Y) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y →
      D.zeroSource a Y y = -fderiv ℝ (D.root a Y) y (D.X y) / (D.u y)^2 ∧
      D.zeroField a Y y = D.proj (D.root a Y) y := by
  filter_upwards [h.time,h.shift,h.ra.continuous.continuousAt.eventually_ne h.positive.ne']
    with y ht hx ha
  intro hy
  have he : D.zeroSource a Y y = -fderiv ℝ (D.root a Y) y (D.X y) / (D.u y)^2 := by
    rw [hx,ht,map_smul,smul_eq_mul,zeroSource]
    field_simp
  exact ⟨he,by rw [zeroField,he,neg_div,neg_smul,proj,sub_eq_add_neg]⟩

lemma zero_side_derivs (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hb : D.Factors a Y) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y →
      fderiv ℝ (D.root a Y) y (D.zeroField a Y y) = D.zeroSpeed m y ∧
      fderiv ℝ (C.angle ∘ D.j) y (D.zeroField a Y y) = 0 ∧
      fderiv ℝ (F.H₀ ∘ D.j) y (D.zeroField a Y y) = D.zeroSource a Y y := by
  filter_upwards [D.on_side,eventually_eventually_nhds.mpr (pull_root hb),zero_identity hb]
    with y hy hj h0
  intro ht
  obtain ⟨hz,hN,hi⟩ := hy ht
  obtain ⟨hv,hw⟩ := h0 ht
  have he : D.root a Y =ᶠ[𝓝 y] P.L ∘ D.j := by
    filter_upwards [hj,D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht)] with z hh hz'
    exact hh hz'
  have hp := D.along hz hi (P.regular _) he
  rw [hw,pulled_deriv hz (P.regular _) he,
    D.one_deriv hz (C.angle_smooth h.mass _), D.one_deriv hz (F.time_smooth _),
    S.along_unique hp (S.along_lapse _), C.angle_gradient h,F.time_gradient,hv,
    pulled_deriv hz (P.regular _) he,hz.2.2.2.1,hz.2.2.1,Static.V,P.L_self,h.speed,
    zeroSpeed,hN]
  exact ⟨rfl,rfl,rfl⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
