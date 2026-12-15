import JSPPenrose.TwistSide
import JSPPenrose.TwistVanishing

/-! Fifth-order cancellation in the twice-lapse-weighted current at a zero-lapse face. -/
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

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X} {R : Potentials d}

open Twist

variable {a : SpatialPoint → ℝ} {Y : SpatialPoint → SpatialPoint}

def normalRemainder (D : Patch S) (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint)
    (y : SpatialPoint) :=
  -2 * D.A.t y * a y * D.angularSize Y y * fderiv ℝ D.u y (D.scaledGrad a Y y)
  - D.radicand a Y y * D.strain y (Y y) (D.scaledGrad a Y y)
  + D.A.t y * a y ^ 2 * D.angularRate Y y (D.scaledGrad a Y y)
  + D.A.t y * (D.scaledRate a Y y (Y y)) ^ 2

namespace Factors
variable (h : D.Factors a Y)
include h

lemma rad_cont : ContinuousAt (D.radicand a Y) D.p :=
  (h.ra.continuous.continuousAt.pow 2).sub ((D.A.t.continuous.continuousAt.pow 2).mul
    h.angular_smooth.self_of_nhds.continuousAt)

lemma coefficient_cont : ContinuousAt (D.normalRemainder a Y) D.p := by
  have ht := D.A.t.continuous.continuousAt (x := D.p)
  have ha := h.ra.continuous.continuousAt (x := D.p)
  have hy := h.rY.continuous.continuousAt (x := D.p)
  have hs := h.angular_smooth.self_of_nhds.continuousAt
  have hd := (D.u_reg.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
  have hw := h.grad_cont
  have h1 := ((((continuousAt_const (y := (-2:ℝ))).mul ht).mul ha).mul hs).mul (hd.clm_apply hw)
  have h2 := h.rad_cont.mul (strain_cont hy hw)
  have h3 := (ht.mul (ha.pow 2)).mul (h.angular_cont.clm_apply hw)
  have h4 := ht.mul ((h.scaled_cont.clm_apply hy).pow 2)
  exact ((h1.sub h2).add h3).add h4

lemma fifth_order : ∀ᶠ y in 𝓝 D.p,
    D.directTerm y = D.A.t y ^ 5 * D.normalRemainder a Y y := by
  filter_upwards [h.norm_factor,h.time,h.shift,h.rate,h.grad] with y hn hu hx hd hg
  rw [directTerm,hn,field,hu,hx,hd,hg,strain_scale]
  simp only [normalRemainder,scaledRate,radicand,angularSize,map_smul,smul_apply,smul_eq_mul,
    sub_apply]
  ring

theorem controlled (O : Restriction S R i) (H : Equations R) : D.Controlled R i := by
  have ha := h.ra.continuous.continuousAt (x := D.p)
  refine ⟨fun y => D.normalRemainder a Y y / (2 * a y * D.radicand a Y y ^ 2),
    h.coefficient_cont.div ((continuousAt_const.mul ha).mul (h.rad_cont.pow 2))
      (mul_ne_zero (mul_ne_zero two_ne_zero h.positive.ne')
        (pow_ne_zero 2 (radicand_pos h).self_of_nhds.ne')),?_⟩
  filter_upwards [D.side_current O H,h.fifth_order.filter_mono nhdsWithin_le_nhds,
    h.norm_factor.filter_mono nhdsWithin_le_nhds,h.time.filter_mono nhdsWithin_le_nhds,
    (ha.eventually_ne h.positive.ne').filter_mono nhdsWithin_le_nhds,
    (radicand_pos h).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with y hy he hn hu hap hr ht
  change 0 < D.A.t y at ht
  apply mul_left_cancel₀ (show 2 * D.u y ≠ 0 by
    rw [hu]
    exact mul_ne_zero two_ne_zero (mul_ne_zero ht.ne' hap))
  rw [hy.2.2,he,hn,hu]
  field_simp

end Factors
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
