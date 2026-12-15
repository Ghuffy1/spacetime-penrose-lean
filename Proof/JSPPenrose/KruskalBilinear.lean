import JSPPenrose.KruskalProper
import JSPPenrose.KruskalVelocity

/-! Kruskal inner products on both null axes and throughout the exterior. -/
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

variable {s : ℝ}

def alpha (m s : ℝ) := -(8*m^2 / horizonFactor s ^ 2)
def beta (m s : ℝ) := radiusOfNorm m s ^ 2

def pair (a b : ℝ) (v w : Space) : ℝ :=
  a * (v.1.1 * w.1.2 + v.1.2 * w.1.1) + b * inner ℝ v.2 w.2

def bil (m s : ℝ) := pair (alpha m s) (beta m s)
def dot (m s : ℝ) := pair (deriv (alpha m) s) (deriv (beta m) s)

lemma pair_symm (a b : ℝ) (v w : Space) : pair a b v w = pair a b w v := by
  unfold pair
  rw [real_inner_comm]
  ring

lemma pair_add (a b : ℝ) (v u w : Space) : pair a b (v+u) w = pair a b v w + pair a b u w := by
  simp [pair,inner_add_left]
  ring

lemma pair_smul (a b c : ℝ) (v w : Space) : pair a b (c • v) w = c * pair a b v w := by
  simp [pair,real_inner_smul_left]
  ring

lemma bil_quad (m s : ℝ) (v : Space) : bil m s v v = square m s v := by
  rw [bil,pair,real_inner_self_eq_norm_sq,square,beta,alpha]
  ring

lemma bil_symm (m s : ℝ) (v w : Space) : bil m s v w = bil m s w v := pair_symm _ _ _ _

lemma bil_add (m s : ℝ) (v u w : Space) : bil m s (v+u) w = bil m s v w + bil m s u w :=
  pair_add _ _ _ _ _

lemma bil_smul (m s c : ℝ) (v w : Space) : bil m s (c • v) w = c * bil m s v w :=
  pair_smul _ _ _ _ _

lemma polarize (m s : ℝ) (v w : Space) :
    square m s (v+w) = square m s v + square m s w + 2*bil m s v w := by
  rw [← bil_quad,bil_add,bil_symm _ _ v (v+w),bil_symm _ _ w (v+w),
    bil_add,bil_add,bil_quad,bil_quad,bil_symm _ _ w v]
  ring

lemma alpha_smooth (m : ℝ) (hs : s < 1) : ContDiffAt ℝ ∞ (alpha m) s := by
  have h := sub_pos.mpr hs
  unfold alpha horizonFactor
  fun_prop (disch := first | positivity | assumption)

lemma beta_smooth (m : ℝ) (hs : s < 1) : ContDiffAt ℝ ∞ (beta m) s := by
  have h := sub_pos.mpr hs
  unfold beta radiusOfNorm
  fun_prop (disch := first | positivity | assumption)

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
