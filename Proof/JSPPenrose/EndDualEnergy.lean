import JSPPenrose.DevelopLinearBounds

/-! Convergence of the inverse-metric contraction of covectors with converging norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
open scoped Instances
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

lemma inverse_euclidean : (euclidean E).IsInvertible :=
  ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv,rfl⟩

lemma euclidean_pair (v : Dual E) :
    v ((euclidean E).inverse v) = ‖v‖^2 := by
  let L := InnerProductSpace.toDual ℝ E
  have h : (euclidean E).inverse v = L.symm v :=
    inverse_euclidean.inverse_apply_eq.mpr (L.apply_symm_apply v).symm
  rw [h]
  have he : v (L.symm v) = inner ℝ (L.symm v) (L.symm v) := by
    calc
      v (L.symm v) = L (L.symm v) (L.symm v) := by rw [L.apply_symm_apply]
      _ = inner ℝ _ _ := InnerProductSpace.toDual_apply_apply
  rw [he,real_inner_self_eq_norm_sq,L.symm.norm_map]

lemma inverse_metric_energy {α : Type*} {l : Filter α} {G : α → Form E}
    {v : α → Dual E} {m : ℝ} (hg : Tendsto G l (𝓝 (euclidean E)))
    (hv : Tendsto (fun x => ‖v x‖) l (𝓝 m)) :
    Tendsto (fun x => v x ((G x).inverse (v x))) l (𝓝 (m^2)) := by
  have hi : Tendsto (fun x => (G x).inverse) l (𝓝 (euclidean E).inverse) :=
    (inverse_euclidean.contDiffAt_map_inverse (n := ∞)).continuousAt.tendsto.comp hg
  have hd := (hv.mul ((hi.sub (tendsto_const_nhds (x := (euclidean E).inverse))).norm.mul hv))
  rw [sub_self,norm_zero,zero_mul,mul_zero] at hd
  have hz : Tendsto (fun x => v x ((G x).inverse (v x)) - ‖v x‖^2) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hd
    apply Eventually.of_forall
    intro x
    rw [← euclidean_pair (v x),← map_sub,← sub_apply]
    exact ((v x).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((G x).inverse - (euclidean E).inverse).le_opNorm _) (norm_nonneg _))
  simpa only [sub_add_cancel,zero_add] using hz.add (hv.pow 2)

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
