import JSPPenrose.HorizonStationary

/-! Identification of the full second fundamental form on the one-sided Kruskal graph. -/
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
variable {n : SpatialPoint → Space}

def extrinsic (m : ℝ) (g : SpatialPoint → Space) (s : ℝ) (z : SpatialPoint) (b : Space)
    (v w : SpatialPoint) :=
  (bending m g s z v b + bending m g s z w b - bending m g s z (v+w) b)/4

lemma tensor_add (D : Patch S) (z v w : SpatialPoint) :
    D.tensor z (v+w) (v+w) = D.tensor z v v + D.tensor z w w + 2 * D.tensor z v w := by
  simp only [tensor,J,map_add,add_apply]
  rw [S.g.tensor_symmetric _ (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) D.j z w) (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) D.j z v)]
  ring

lemma stationary_near :
    ∀ᶠ z in 𝓝 D.p, 0 < D.A.t z → ∀ v w,
      lieDerivative D.G D.X z v w + 2 * D.u z * D.tensor z v w = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr D.on_side,D.X_reg] with z hj hx
  intro ht
  have ha : ∀ᶠ y in 𝓝 z, D.Admissible y :=
    (hj.and (D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht))).mono
      fun _ hy => (hy.1 hy.2).1
  exact local_stationary ha (hx.differentiableAt (by simp))

theorem extrinsic_inside (hm : 0 < m) (hg : D.Extends (coords F) g)
    (he : ∀ᶠ y in 𝓝 D.p, D.Splits m g n y) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → ∀ v w,
      D.tensor y v w = extrinsic m g (D.N y) y (n y) v w := by
  filter_upwards [open_matches hm hg,he,D.g_reg,D.X_reg,D.regular_N,stationary_near (D := D)]
    with y hy hs hG hX hN ht
  intro hp v w
  have hd (a : SpatialPoint) : bending m g (D.N y) y a (n y) = -2 * D.tensor y a a := by
    have hj := lie_bending (hy hp) hs (hG.differentiableAt (by simp))
      (hX.differentiableAt (by simp)) (hN.differentiableAt (by simp)) a
    apply mul_left_cancel₀ (hy hp).self_of_nhds.lapse.ne'
    rw [hj]
    linarith only [ht hp a a]
  rw [extrinsic,hd,hd,hd,D.tensor_add]
  ring

lemma bending_cont (m : ℝ) (hs : D.N D.p < 1) (hg : ContDiffAt ℝ ∞ g D.p)
    (hn : ContinuousAt n D.p) (v : SpatialPoint) :
    ContinuousAt (fun y => bending m g (D.N y) y v (n y)) D.p :=
  acceleration_cont m hs D.regular_N.self_of_nhds.continuousAt hg.continuousAt
    (vel_reg hg v).continuousAt (second_cont hg v v) hn

theorem tensor_limit (hm : 0 < m) (h0 : D.N D.p = 0) (hg : D.Extends (coords F) g)
    (hn : SmoothNear n D.p) (he : ∀ᶠ y in 𝓝 D.p, D.Splits m g n y) (v w : SpatialPoint) :
    Tendsto (fun y => D.tensor y v w) (𝓝[D.side] D.p)
      (𝓝 (extrinsic m g 0 D.p (n D.p) v w)) := by
  have hc := bending_cont m (h0.trans_lt zero_lt_one) hg.1.self_of_nhds
    hn.self_of_nhds.continuousAt
  have ht : ContinuousAt (fun y => extrinsic m g (D.N y) y (n y) v w) D.p :=
    (((hc v).add (hc w)).sub (hc (v+w))).div_const 4
  rw [← h0]
  exact ht.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_iff.mpr
    ((extrinsic_inside hm hg he).mono fun _ hy hy' => (hy hy' v w).symm))

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
