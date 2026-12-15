import JSPPenrose.KruskalNormRate
import JSPPenrose.KruskalGenerator

/-! Koszul contraction with the acceleration of a curve in Kruskal coordinates. -/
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

/-- Twice the metric pairing of covariant acceleration with the test vector.
For a spherical angular component the Euclidean normal part pairs to zero
with angular tangent vectors. -/
def acceleration (m s : ℝ) (p v a w : Space) : ℝ :=
  2 * bil m s a w + 2 * changeNorm s p v * dot m s v w - changeNorm s p w * dot m s v v

lemma acceleration_add (m s : ℝ) (p v a w z : Space) :
    acceleration m s p v a (w+z) =
      acceleration m s p v a w + acceleration m s p v a z := by
  unfold acceleration bil dot
  rw [pair_symm _ _ a (w+z),pair_symm _ _ v (w+z),pair_add,pair_add,
    change_add,pair_symm _ _ w a,pair_symm _ _ z a,pair_symm _ _ w v,pair_symm _ _ z v]
  ring

lemma acceleration_smul (m s c : ℝ) (p v a w : Space) :
    acceleration m s p v a (c • w) = c * acceleration m s p v a w := by
  unfold acceleration bil dot
  rw [pair_symm _ _ a (c • w),pair_symm _ _ v (c • w),pair_smul,pair_smul,
    change_smul,pair_symm _ _ w a,pair_symm _ _ w v]
  ring

lemma generator_change (m s : ℝ) (p : Space) : changeNorm s p (generator m p) = 0 := by
  unfold changeNorm generator
  simp only
  ring

lemma generator_derivative (m : ℝ) (p : Space) (v : Space) :
    fderiv ℝ (generator m) p v = generator m v := by
  have h := (fst ℝ (ℝ × ℝ) SpatialPoint).hasFDerivAt (x := p)
  have hu := h.fst.const_mul (-kappa m)
  have hv := h.snd.const_mul (kappa m)
  have hw := (hu.prodMk hv).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : SpatialPoint) p)
  have he : fderiv ℝ (generator m) p = _ := hw.fderiv
  rw [he]
  rfl

lemma generator_comp {g : SpatialPoint → Space} {p : SpatialPoint}
    (m : ℝ) (hg : DifferentiableAt ℝ g p) (v : SpatialPoint) :
    fderiv ℝ (generator m ∘ g) p v = generator m (fderiv ℝ g p v) := by
  rw [fderiv_comp p ((generator_smooth m).differentiable (by simp) _) hg,
    comp_apply,generator_derivative]

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
