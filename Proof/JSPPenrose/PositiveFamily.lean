import JSPPenrose.TransitionFamily

/-! Uniform comparison below for a compact family of rescaled fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {S : Set FirstData} {A : CovariantTensor} {v : E}

theorem normForm_pos (ha : A.PosDef) (hv : v ≠ 0) : 0 < normForm A v := by
  have hz : WithLp.ofLp v ≠ 0 := by
    intro he
    exact hv (congrArg (WithLp.toLp 2) he)
  have ht := ha.dotProduct_mulVec_pos hz
  rw [normForm_matrix] at ht
  exact ht

theorem normForm_smul (A : CovariantTensor) (a : ℝ) (v : E) :
    normForm A (a • v) = a^2 * normForm A v := by
  simp only [normForm,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem normForm_continuous : Continuous (fun w : FirstData × E => normForm w.1.1 w.2) := by
  unfold normForm
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have h : Continuous (fun w : FirstData × E => w.1.1 i j) :=
    (tensorEntryMap i j).continuous.comp (continuous_fst.fst)
  exact (h.mul ((PiLp.continuous_apply 2 _ i).comp continuous_snd)).mul
    ((PiLp.continuous_apply 2 _ j).comp continuous_snd)

set_option maxHeartbeats 850000 in
theorem PositiveFamily.lower (h : PositiveFamily S) :
    ∃ c : ℝ, 0 < c ∧ ∀ d ∈ S, ∀ v : E, c * ‖v‖^2 ≤ normForm d.1 v := by
  let T := S ×ˢ sphere (0:E) 1
  let F : FirstData × E → ℝ := fun w => normForm w.1.1 w.2
  have he : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ T, c ≤ F w := by
    by_cases ht : T.Nonempty
    · obtain ⟨w,hw,hm⟩ := (h.compact.prod (isCompact_sphere (0:E) 1)).exists_isMinOn
        ht normForm_continuous.continuousOn
      have hn : ‖w.2‖ = 1 := by simpa using hw.2
      exact ⟨F w,normForm_pos (h.positive w.1 hw.1)
        (norm_pos_iff.mp (by rw [hn]; norm_num)),fun z hz => (show F w ≤ F z from hm hz)⟩
    exact ⟨1,one_pos,fun w hw => (ht ⟨w,hw⟩).elim⟩
  obtain ⟨c,hc,hm⟩ := he
  refine ⟨c,hc,fun d hd v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,normForm]
  have hp := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  have hw : c ≤ normForm d.1 (‖v‖⁻¹ • v) := hm (d,‖v‖⁻¹ • v) ⟨hd,hu⟩
  rw [normForm_smul,inv_pow,inv_mul_eq_div] at hw
  exact (le_div_iff₀ (by positivity)).mp hw

end JSPPenrose.RestCorrection
