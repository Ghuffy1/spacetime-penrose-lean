import JSPPenrose.KruskalPullback

/-! Positive definiteness and injectivity of the extended graph differential. -/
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

lemma symmetric (D : Patch S) (v w : SpatialPoint) :
    D.G D.p v w = D.G D.p w v := by
  have hc (a b : SpatialPoint) : ContinuousAt (fun x => D.G x a b) D.p :=
    (D.g_reg.self_of_nhds.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply on_face_eq (D := D) (hc v w) (hc w v)
  filter_upwards [D.on_side] with y hy
  intro ht
  have h := (hy ht).1.2.2.2.2
  rw [h,h,S.g.metric.symm]

lemma nonnegative (D : Patch S) (v : SpatialPoint) : 0 ≤ D.G D.p v v := by
  have hc : ContinuousAt (fun x => D.G x v v) D.p :=
    (D.g_reg.self_of_nhds.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply isClosed_Ici.mem_of_frequently_of_tendsto _ hc.tendsto
  apply ((D.A.approach D.face).and_eventually D.on_side).mono
  intro y hy
  have hj := (hy.2 hy.1).1
  rw [hj.2.2.2.2]
  by_cases hz : D.J y v = 0
  · simp [hz]
  exact (S.g.metric.pos _ _ hz).le

theorem positive (D : Patch S) {v : SpatialPoint} (hv : v ≠ 0) : 0 < D.G D.p v v := by
  apply (D.nonnegative v).lt_of_ne
  intro h0
  apply hv
  apply D.inv.injective
  rw [map_zero]
  ext w
  simp only [zero_apply]
  by_contra ht
  let a := D.G D.p v w
  let d := D.G D.p w w
  have hd : 0 ≤ d := D.nonnegative w
  have h := D.nonnegative (-(d+1) • v + a • w)
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,D.symmetric w v,← h0] at h
  have ha : 0 < a^2 := sq_pos_of_ne_zero ht
  change 0 ≤ -(d+1) * (-(d+1)*0 + a*a) + a * (-(d+1)*a + a*d) at h
  nlinarith only [h,ha,mul_nonneg hd ha.le]

theorem immersion (hm : 0 < m) (h0 : D.N D.p = 0) (hg : D.Extends (coords F) g) :
    Function.Injective (fderiv ℝ g D.p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hn
  have he := D.positive hn
  rw [seam_pullback hm h0 hg,hv] at he
  simp [square] at he

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
