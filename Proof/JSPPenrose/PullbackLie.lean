import JSPPenrose.KillingSlice
import JSPPenrose.SchwarzschildLieCoordinates

/-! Naturality of the Lie derivative for related vector fields and a smooth metric pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Change
open SchwarzschildGraph
open scoped Develop.Instances
open ContinuousLinearMap
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 2300000
variable {z : SpatialPoint} {f X Y : SpatialPoint → SpatialPoint} {g G : MetricField}

lemma value_rate (hg : DifferentiableAt ℝ g z) (v w u : SpatialPoint) :
    fderiv ℝ (fun y => g y v w) z u = fderiv ℝ g z u v w := by
  rw [fderiv_clm_apply (hg.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply hg (differentiableAt_const v)]
  simp

lemma pull_rate (hf : ContDiffAt ℝ ∞ f z) (hg : DifferentiableAt ℝ g (f z))
    (hG : ∀ᶠ y in 𝓝 z, ∀ v w, G y v w = g (f y) (fderiv ℝ f y v) (fderiv ℝ f y w))
    (v w u : SpatialPoint) :
    fderiv ℝ (fun y => G y v w) z u =
      fderiv ℝ g (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) (fderiv ℝ f z w) +
      g (f z) (fderiv ℝ (fderiv ℝ f) z u v) (fderiv ℝ f z w) +
      g (f z) (fderiv ℝ f z v) (fderiv ℝ (fderiv ℝ f) z u w) := by
  have hd := hf.differentiableAt (by simp)
  have hs := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hv := hs.clm_apply (differentiableAt_const v)
  have hw := hs.clm_apply (differentiableAt_const w)
  have he : (fun y => G y v w) =ᶠ[𝓝 z] fun y =>
      (g ∘ f) y (fderiv ℝ f y v) (fderiv ℝ f y w) := hG.mono fun _ hy => hy v w
  rw [he.fderiv_eq,fderiv_clm_apply ((hg.comp z hd).clm_apply hv) hw,
    fderiv_clm_apply (hg.comp z hd) hv,fderiv_comp z hg hd,
    fderiv_clm_apply hs (differentiableAt_const v),fderiv_clm_apply hs (differentiableAt_const w)]
  simp [add_apply]
  ring

lemma shift_rate (hf : ContDiffAt ℝ ∞ f z) (hX : DifferentiableAt ℝ X z)
    (hY : DifferentiableAt ℝ Y (f z)) (he : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (X y) = Y (f y))
    (v : SpatialPoint) :
    fderiv ℝ Y (f z) (fderiv ℝ f z v) = fderiv ℝ f z (fderiv ℝ X z v) +
      fderiv ℝ (fderiv ℝ f) z (X z) v := by
  have hs := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hj : (Y ∘ f) =ᶠ[𝓝 z] fun y => fderiv ℝ f y (X y) := he.mono fun _ hy => hy.symm
  have h := hj.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hY (hf.differentiableAt (by simp)),fderiv_clm_apply hs hX] at h
  rw [← (hf.isSymmSndFDerivAt (by simp)).eq v (X z)]
  exact DFunLike.congr_fun h v

theorem lie_pull (hf : ContDiffAt ℝ ∞ f z) (hg : DifferentiableAt ℝ g (f z))
    (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y (f z))
    (hG : ∀ᶠ y in 𝓝 z, ∀ v w, G y v w = g (f y) (fderiv ℝ f y v) (fderiv ℝ f y w))
    (he : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (X y) = Y (f y)) (v w : SpatialPoint) :
    lieDerivative G X z v w =
      lieDerivative g Y (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := by
  unfold lieDerivative
  rw [pull_rate hf hg hG,hG.self_of_nhds,hG.self_of_nhds,he.self_of_nhds,
    value_rate hg,shift_rate hf hX hY he v,shift_rate hf hX hY he w]
  simp only [map_add,add_apply]
  ring

end Robinson.Change

end JSPPenrose.FixedProfileJet.ExhaustionData
