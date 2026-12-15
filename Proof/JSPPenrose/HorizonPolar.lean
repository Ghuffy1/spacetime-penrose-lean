import JSPPenrose.HorizonUnit

/-! First variation of the product of a defining radius and unit direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Patch
open scoped Develop.Instances
open ContinuousLinearMap
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 1800000
variable {p : SpatialPoint} {T : SpatialPoint → ℝ} {a : SpatialPoint → SpatialPoint}

def polar (T : SpatialPoint → ℝ) (a : SpatialPoint → SpatialPoint) (y : SpatialPoint) :=
  (1 + T y) • a y

lemma polar_length (hr : ContDiffAt ℝ ∞ T p) (hz : T p = 0)
    (hu : ∀ᶠ y in 𝓝 p, ‖a y‖ = 1) :
    (fun y => ‖polar T a y‖) =ᶠ[𝓝 p] fun y => 1 + T y := by
  have hp : 0 < 1 + T p := by simp [hz]
  filter_upwards [hu,(continuousAt_const.add hr.continuousAt).eventually (lt_mem_nhds hp)]
    with y hy ht
  change 0 < 1 + T y at ht
  rw [polar,norm_smul,hy,mul_one,Real.norm_of_nonneg (le_of_lt ht)]

theorem polar_kernel (hr : ContDiffAt ℝ ∞ T p) (hz : T p = 0)
    (ha : ContDiffAt ℝ ∞ a p) (hu : ∀ᶠ y in 𝓝 p, ‖a y‖ = 1)
    {v : SpatialPoint} (hv : fderiv ℝ (polar T a) p v = 0) :
    fderiv ℝ T p v = 0 ∧ fderiv ℝ a p v = 0 := by
  have hd := (hr.differentiableAt (by simp)).hasFDerivAt.const_add 1
  have hs := hd.smul (ha.differentiableAt (by simp)).hasFDerivAt
  have hp : polar T a p ≠ 0 := by
    simp only [polar,hz,add_zero,one_smul]
    exact norm_ne_zero_iff.mp (by rw [hu.self_of_nhds]; exact one_ne_zero)
  have hn : ContDiffAt ℝ ∞ (norm : SpatialPoint → ℝ) (polar T a p) :=
    contDiffAt_id.norm ℝ hp
  have hD : DifferentiableAt ℝ (polar T a) p := hs.differentiableAt
  have he := ((hn.differentiableAt (by simp)).hasFDerivAt.comp p hD.hasFDerivAt).unique
    (hd.congr_of_eventuallyEq (polar_length hr hz hu))
  have ht : fderiv ℝ T p v = 0 := by
    rw [← he,comp_apply,hv,map_zero]
  refine ⟨ht,?_⟩
  unfold polar at hv
  have hq := congrArg (fun L : SpatialPoint →L[ℝ] SpatialPoint => L v) hs.fderiv
  change fderiv ℝ (polar T a) p v = _ at hq
  change fderiv ℝ (polar T a) p v = _ at hv
  rw [hv] at hq
  simpa [hz,ht] using hq.symm

lemma local_surjection {Z : SpatialPoint → SpatialPoint} (h : ContDiffAt ℝ ∞ Z p)
    (hi : Function.Injective (fderiv ℝ Z p)) : map Z (𝓝 p) = 𝓝 (Z p) := by
  let L := (fderiv ℝ Z p).toLinearMap
  have hb : Function.Bijective L := ⟨hi,(LinearMap.injective_iff_surjective (f := L)).mp hi⟩
  let A := (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv
  have hd : HasFDerivAt Z (A : SpatialPoint →L[ℝ] SpatialPoint) p :=
    (h.differentiableAt (by simp)).hasFDerivAt
  exact (h.hasStrictFDerivAt hd (by simp)).map_nhds_eq_of_equiv

end Robinson.Patch

end JSPPenrose.FixedProfileJet.ExhaustionData
