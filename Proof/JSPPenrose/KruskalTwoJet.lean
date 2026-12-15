import JSPPenrose.KruskalAcceleration

/-! Acceleration paired with tangential vectors and the stationary generator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Kruskal
open SchwarzschildGraph
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
variable {m l t : ℝ}

open ContinuousLinearMap
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 125000
variable {s : ℝ} {x : Space}

variable {g : SpatialPoint → Space} {N : SpatialPoint → ℝ} {p : SpatialPoint}

def vel (g : SpatialPoint → Space) (v : SpatialPoint) (p : SpatialPoint) := fderiv ℝ g p v
def second (g : SpatialPoint → Space) (p v w : SpatialPoint) := fderiv ℝ (vel g w) p v

lemma vel_reg (hg : ContDiffAt ℝ ∞ g p) (v : SpatialPoint) :
    ContDiffAt ℝ ∞ (vel g v) p :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma second_eq (hg : ContDiffAt ℝ ∞ g p) (v w : SpatialPoint) :
    second g p v w = fderiv ℝ (fderiv ℝ g) p v w := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold second vel
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

lemma second_symm (hg : ContDiffAt ℝ ∞ g p) (v w : SpatialPoint) :
    second g p v w = second g p w v := by
  rw [second_eq hg,second_eq hg]
  exact (hg.isSymmSndFDerivAt (by simp)).eq v w

theorem tangent_rate (m : ℝ) (hg : ContDiffAt ℝ ∞ g p) (hN : DifferentiableAt ℝ N p)
    (hs : N p < 1) (he : product ∘ g =ᶠ[𝓝 p] capacity ∘ N) (v w : SpatialPoint) :
    acceleration m (N p) (g p) (vel g v p) (second g p v v) (vel g w p) =
      2*fderiv ℝ (fun z => bil m (N z) (vel g v z) (vel g w z)) p v -
      fderiv ℝ (fun z => bil m (N z) (vel g v z) (vel g v z)) p w := by
  have hd (u) := (vel_reg hg u).differentiableAt (by simp)
  have ht (u) : changeNorm (N p) (g p) (vel g u p) = fderiv ℝ N p u :=
    norm_rate (hg.differentiableAt (by simp)) hN hs he u
  rw [moving m hs hN (hd v) (hd w),moving m hs hN (hd v) (hd v),acceleration,ht,ht]
  have hj : fderiv ℝ (vel g v) p w = second g p v w := second_symm hg _ _
  rw [hj,bil_symm _ _ (second g p v w) (vel g v p)]
  unfold second
  ring

theorem killing_rate (m : ℝ) (hg : ContDiffAt ℝ ∞ g p) (hN : DifferentiableAt ℝ N p)
    (hs : N p < 1) (he : product ∘ g =ᶠ[𝓝 p] capacity ∘ N) (v : SpatialPoint) :
    acceleration m (N p) (g p) (vel g v p) (second g p v v) (generator m (g p)) =
      2*fderiv ℝ (fun z => bil m (N z) (vel g v z) ((generator m ∘ g) z)) p v := by
  have hd := hg.differentiableAt (by simp)
  have ht : changeNorm (N p) (g p) (vel g v p) = fderiv ℝ N p v := norm_rate hd hN hs he v
  have hj := ((generator_smooth m).differentiable (by simp) _).comp p hd
  rw [moving m hs hN ((vel_reg hg v).differentiableAt (by simp)) hj,acceleration,ht,
    generator_change,generator_comp m hd]
  change _ = 2 * (_ + _ + bil m (N p) (vel g v p) (generator m (vel g v p)))
  rw [bil_symm _ _ (vel g v p) (generator m (vel g v p)),skew]
  simp only [second,Function.comp_apply]
  ring

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
