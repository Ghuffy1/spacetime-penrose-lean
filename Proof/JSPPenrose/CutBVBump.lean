import JSPPenrose.CutBVSequence

/-! A smooth cutoff supplies compact support with a fixed additive cost. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts.Euclidean
open EllipticPdes.Analysis EllipticPdes.Analysis.FrechetKolmogorov
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L" => EucL2 3
variable {f : V → ℝ} {A R M : ℝ} {S : Set L}


variable {z : V} {χ : ContDiffBump z}

lemma smooth (hs : ∀ p ∈ tsupport χ, ContDiffAt ℝ ∞ f p) :
    ContDiff ℝ 1 ((χ : V → ℝ) * f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ tsupport χ
  · exact χ.contDiffAt.mul ((hs p hp).of_le (by simp))
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with x hx
  simp [hx,Pi.mul_apply]

lemma bump (hu : ∀ p, f p ∈ Icc (0:ℝ) 1)
    (hs : ∀ p ∈ tsupport χ, ContDiffAt ℝ ∞ f p) :
    (∫ z, ‖fderiv ℝ ((χ : V → ℝ) * f) z‖) ≤
      (∫ z in tsupport χ, ‖fderiv ℝ f z‖) + ∫ z in tsupport χ, ‖fderiv ℝ χ z‖ := by
  have hc : IsCompact (tsupport χ) := by rw [χ.tsupport_eq]; exact isCompact_closedBall _ _
  have hl : tsupport (fderiv ℝ ((χ : V → ℝ) * f)) ⊆ tsupport χ :=
    (tsupport_fderiv_subset ℝ).trans tsupport_mul_subset_left
  have hr (p : V) (hp : p ∉ tsupport χ) : ‖fderiv ℝ ((χ : V → ℝ) * f) p‖ = 0 :=
    norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (mt (@hl p) hp))
  have hi : IntegrableOn (fun z => ‖fderiv ℝ f z‖) (tsupport χ) :=
    (show ContinuousOn (fun z => ‖fderiv ℝ f z‖) (tsupport χ) from
      fun p hp => ((hs p hp).continuousAt_fderiv (by simp)).norm.continuousWithinAt).integrableOn_compact hc
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hj := (hχ.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
    (μ:=volume) hc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hr,← integral_add hi hj]
  apply setIntegral_mono_on
    (((smooth hs).continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact hc)
    (hi.add hj) hc.measurableSet
  intro x hx
  rw [fderiv_mul hχ.differentiable_one.differentiableAt ((hs x hx).differentiableAt (by simp))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg χ.nonneg,Real.norm_of_nonneg (hu x).1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) χ.le_one)
    (mul_le_of_le_one_left (norm_nonneg _) (hu x).2)

end Robinson.Cuts.Euclidean
end JSPPenrose.FixedProfileJet.ExhaustionData
