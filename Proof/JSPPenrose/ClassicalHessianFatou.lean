import JSPPenrose.ShiftSlopeFatou

/-! A uniform squared-Hessian bound from the simultaneous translated estimates in dimension three. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem classical_hessian_of_shift_energy {D T : Set SpatialPoint} (hd : IsOpen D) (sub : D ⊆ T)
    {u : SpatialPoint → ℝ} (hu : ContDiffOn ℝ 2 u D)
    {B a : ℝ} (hb : 0 ≤ B) (ha : 0 < a)
    (shift : ∀ (i : SpatialIndex) (t : ℝ), t ≠ 0 → |t| ≤ a →
      MemLp (shiftSlope u i t) 2 (volume.restrict T) ∧
      (∫ x in T, ‖shiftSlope u i t x‖^2) ≤ B) :
    IntegrableOn (weakHessianSquare (classicalSecond u)) D volume ∧
    (∫ x in D, weakHessianSquare (classicalSecond u) x) ≤ 9 * B := by
  obtain ⟨t,_,step,ht⟩ := exists_seq_strictAnti_tendsto' ha
  have seq : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun n => (step n).1.ne'⟩
  have entry (j i : SpatialIndex) :
      Integrable (fun x => classicalSecond u j i x ^ 2) (volume.restrict D) ∧
        (∫ x in D, classicalSecond u j i x ^ 2) ≤ B := by
    have s (n : ℕ) := shift i (t n) (step n).1.ne'
      (by rw [abs_of_pos (step n).1]; exact (step n).2.le)
    obtain ⟨cont,lim⟩ := second_shift_limit hd hu j i
    apply component_fatou D (fun n => shiftSlope u i (t n)) j _ B hb
      (cont.aestronglyMeasurable hd.measurableSet)
      (fun n => (s n).1.mono_measure (Measure.restrict_mono sub le_rfl))
    · intro n
      have m := (s n).1
      exact (setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m)
        (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall sub)).trans (s n).2
    · filter_upwards [ae_restrict_mem hd.measurableSet] with x hx
      exact (lim x hx).comp seq
  have row (j : SpatialIndex) : Integrable (fun x => ∑ i, classicalSecond u j i x ^ 2)
      (volume.restrict D) := integrable_finsetSum _ (fun i _ => (entry j i).1)
  refine ⟨integrable_finsetSum _ (fun j _ => row j),?_⟩
  unfold weakHessianSquare
  rw [integral_finsetSum _ (fun j _ => row j)]
  calc
    _ ≤ ∑ _j : SpatialIndex, ∑ _i : SpatialIndex, B := by
      apply Finset.sum_le_sum
      intro j _
      rw [integral_finsetSum _ (fun i _ => (entry j i).1)]
      exact Finset.sum_le_sum fun i _ => (entry j i).2
    _ = _ := by simp [SpatialIndex]; ring

end JSPPenrose.CompactFlatHessian
