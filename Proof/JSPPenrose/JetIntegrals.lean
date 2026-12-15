import JSPPenrose.JetMixed

/-! Differentiation of a smooth average with compact support in the integration variable. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


variable {u : E × E → F} {M : Set E}

lemma jet_zero (hu : ContDiff ℝ ∞ u) {x : E} (h : ∀ y, u (x,y) = 0) (y : E) :
    valueJet u (x,y) = 0 := by
  unfold valueJet
  rw [h,← second_eval hu]
  simp [h]

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma avg_deriv (hu : ContDiff ℝ ∞ u) (hm : IsCompact M) (hz : ∀ x ∉ M, ∀ y, u (x,y) = 0)
    (y : E) : HasFDerivAt (fun z => ∫ x, u (x,z)) (∫ x, second u (x,y)) y := by
  let K := closedBall y 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let p : C(K,E) := ⟨Subtype.val,continuous_subtype_val⟩
  let b := family p (second_smooth hu).continuous
  have hb : HasCompactSupport (fun x => ‖b x‖) := by
    apply HasCompactSupport.intro hm
    intro x hx
    rw [norm_eq_zero]
    ext t
    have ht := congrArg Prod.snd (jet_zero hu (hz x hx) (p t))
    exact DFunLike.congr_fun ht _
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z x => u (x,z)) (F' := fun z x => second u (x,z))
    (bound := fun x => ‖b x‖) (closedBall_mem_nhds y one_pos)
    (Eventually.of_forall (fun z => (hu.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
    ((hu.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hm (fun x hx => hz x hx y)))
    ((second_smooth hu).continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall ?_) (b.continuous.norm.integrable_of_hasCompactSupport hb) (Eventually.of_forall ?_)
  · intro x z hz'
    exact (b x).norm_coe_le_norm ⟨z,hz'⟩
  · intro x z _
    exact ((hu.differentiable (by simp) (x,z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right x z))

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
