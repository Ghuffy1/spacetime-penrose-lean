import JSPPenrose.EndCompactTest

/-! Transformation law for a conserved vector density and the corresponding compact tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist
open SmoothFlow ContinuousLinearMap
open scoped Develop.Instances
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]


def densityPush (J : E ≃L[ℝ] E) (a : ℝ) (V : E → E) (z : E) :=
  a⁻¹ • J (V (J.symm z))

variable (J : E ≃L[ℝ] E) {a : ℝ}

lemma axes_integral (ha : 0 < a) (hd : J.toLinearEquiv.toLinearMap.det = a) (f : E → ℝ) :
    (∫ x, f (J x)) = a⁻¹ * ∫ z, f z := by
  have hm : Measure.map J volume = ENNReal.ofReal a⁻¹ • volume := by
    have ht := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E)
      (show J.toLinearEquiv.toLinearMap.det ≠ 0 from hd.trans_ne ha.ne')
    rw [hd,abs_of_pos (inv_pos.mpr ha)] at ht
    exact ht
  have he : MeasurableEmbedding J := J.toHomeomorph.measurableEmbedding
  rw [← he.integral_map,hm,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,
    smul_eq_mul]

lemma densityPush_integral (ha : 0 < a) (hd : J.toLinearEquiv.toLinearMap.det = a)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (V : E → E) :
    (∫ z, fderiv ℝ g z (densityPush J a V z)) =
    ∫ y, fderiv ℝ (g ∘ J) y (V y) := by
  let f := fun z => fderiv ℝ g z (J (V (J.symm z)))
  have he (y : E) : fderiv ℝ (g ∘ J) y (V y) = f (J y) := by
    rw [fderiv_comp y (hg.differentiable (by simp) _) J.differentiableAt,J.fderiv]
    simp only [f,comp_apply,J.symm_apply_apply]
    rfl
  simp_rw [he,densityPush,map_smul,smul_eq_mul]
  rw [integral_const_mul]
  exact (axes_integral J ha hd f).symm

def reserve (J : E ≃L[ℝ] E) (L : ℝ) := (1 + ‖J.toContinuousLinearMap‖) * L

lemma FlatTest.pre {L c : ℝ} {g : E → ℝ} (h : FlatTest g (reserve J L) c) :
    FlatTest (g ∘ J) L c := by
  refine ⟨h.smooth.comp J.contDiff,?_,?_⟩
  · have hk : IsCompact (J ⁻¹' tsupport g) :=
      J.toHomeomorph.isCompact_preimage.mpr h.compact
    apply hk.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hk.isClosed
    exact fun y hy => (show J y ∈ tsupport g from subset_closure hy)
  intro z hz
  apply h.flat
  calc
    ‖J z‖ ≤ ‖J.toContinuousLinearMap‖ * ‖z‖ := J.toContinuousLinearMap.le_opNorm _
    _ < _ := by unfold reserve; nlinarith [norm_nonneg z,norm_nonneg J.toContinuousLinearMap]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
