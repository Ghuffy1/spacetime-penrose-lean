import JSPPenrose.KruskalContinuous
import JSPPenrose.KruskalAngular

/-! Angular tangency, time orientation and orthonormality at a regular or bifurcating horizon. -/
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

variable {n : SpatialPoint → Space}

def Splits (D : Patch S) (m : ℝ) (g n : SpatialPoint → Space) (z : SpatialPoint) :=
  generator m (g z) = D.u z • n z + fderiv ℝ g z (D.X z)

structure UnitFuture (m s : ℝ) (g : SpatialPoint → Space) (z : SpatialPoint) (w : Space) :
    Prop where
  time : bil m s w w = -1
  future : 0 < w.1.1 ∧ 0 < w.1.2
  sphere : inner ℝ (g z).2 w.2 = 0
  normal : ∀ v, bil m s w (fderiv ℝ g z v) = 0
  angular : ∀ v, inner ℝ (g z).2 (fderiv ℝ g z v).2 = 0

lemma normal_here (hm : 0 < m) (h : ∀ᶠ y in 𝓝 z, D.Matches m g y) (he : D.Splits m g n z) :
    UnitFuture m (D.N z) g z (n z) := by
  have hz := h.self_of_nhds
  obtain ⟨hn,ht⟩ := hz.normal hm he
  exact ⟨hn,ht,normal_angular h he,hz.perp he,
    angle_orthogonal (hz.regular.differentiableAt (by simp)) (h.mono fun _ hy => hy.sphere)⟩

lemma open_matches (hm : 0 < m) (hg : D.Extends (coords F) g) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → ∀ᶠ w in 𝓝 y, D.Matches m g w := by
  filter_upwards [eventually_eventually_nhds.mpr (matching hm hg)] with y hy
  intro ht
  exact (hy.and (D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht))).mono
    fun _ h => h.1 h.2

theorem unit_at_seam (hm : 0 < m) (h0 : D.N D.p = 0) (hg : D.Extends (coords F) g)
    (hn : SmoothNear n D.p) (he : ∀ᶠ y in 𝓝 D.p, D.Splits m g n y) :
    UnitFuture m 0 g D.p (n D.p) := by
  have hi : ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → UnitFuture m (D.N y) g y (n y) :=
    ((open_matches hm hg).and he).mono fun _ h ht => normal_here hm (h.1 ht) h.2
  have hc := hn.self_of_nhds.continuousAt
  have hs := hg.1.self_of_nhds
  have hq := D.regular_N.self_of_nhds.continuousAt
  have hp : D.N D.p < 1 := h0.trans_lt zero_lt_one
  have ht : ∀ v, ContinuousAt (vel g v) D.p := fun v => (vel_reg hs v).continuousAt
  have hj : bil m (D.N D.p) (n D.p) (n D.p) = -1 := on_face_eq (D := D)
    (bil_cont m hp hq hc hc) continuousAt_const (hi.mono fun _ hy hh => (hy hh).time)
  rw [← h0]
  refine ⟨hj,?_,?_,?_,?_⟩
  · have hv : 0 ≤ (n D.p).1.1 :=
      isClosed_Ici.mem_of_frequently_of_tendsto
        (((D.A.approach D.face).and_eventually hi).mono fun _ h => (h.2 h.1).future.1.le)
        hc.fst.fst.tendsto
    exact (mul_pos_iff.mp (timelike hj)).resolve_right fun h => hv.not_gt h.1
  · exact on_face_eq (D := D) (hs.continuousAt.snd.inner hc.snd) continuousAt_const
      (hi.mono fun _ hy hh => (hy hh).sphere)
  · intro v
    exact on_face_eq (D := D) (bil_cont m hp hq hc (ht v)) continuousAt_const
      (hi.mono fun _ hy hh => (hy hh).normal v)
  intro v
  exact on_face_eq (D := D) (hs.continuousAt.snd.inner (ht v).snd) continuousAt_const
    (hi.mono fun _ hy hh => (hy hh).angular v)

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
