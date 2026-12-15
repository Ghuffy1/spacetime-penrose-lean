import JSPPenrose.BrayHalfQuadratic

/-! Simultaneous weak limits of bounded Hilbert-space sequences. Fixing the same
filter throughout avoids any compatibility issue between local representatives. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000


namespace Diffuse.Capacity

abbrev seqLim : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem seqLim_le : seqLim ≤ atTop := Ultrafilter.of_le _

theorem bounded_limit {f : ℕ → ℝ} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    ∃ a : ℝ, ‖a‖ ≤ C ∧ Tendsto f seqLim (𝓝 a) := by
  have hs : (↑(Ultrafilter.map f (Ultrafilter.of (atTop : Filter ℕ))) : Filter ℝ) ≤
      𝓟 (closedBall (0:ℝ) C) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (Eventually.of_forall fun i =>
      (mem_closedBall_zero_iff.mpr (h i)))
  obtain ⟨a,ha,h₁⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hs
  rw [Ultrafilter.coe_map] at h₁
  exact ⟨a,mem_closedBall_zero_iff.mp ha,h₁⟩

theorem weak_limit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {u : ℕ → X} {C : ℝ} (h : ∀ i, ‖u i‖ ≤ C) :
    ∃ z : X, ∀ ℓ : X →L[ℝ] ℝ, Tendsto (fun i => ℓ (u i)) seqLim (𝓝 (ℓ z)) := by
  have he (x : X) : ∃ a : ℝ, ‖a‖ ≤ C * ‖x‖ ∧
      Tendsto (fun i => ⟪u i,x⟫) seqLim (𝓝 a) := by
    apply bounded_limit
    intro i
    exact (norm_inner_le_norm (u i) x).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  choose v hv hv' using he
  let L : X →ₗ[ℝ] ℝ :=
    { toFun := v
      map_add' := fun x y => tendsto_nhds_unique (hv' (x+y))
        (by simpa only [inner_add_right] using (hv' x).add (hv' y))
      map_smul' := fun c x => tendsto_nhds_unique (hv' (c • x))
        (by simpa only [inner_smul_right,RingHom.id_apply,smul_eq_mul] using (hv' x).const_mul c) }
  let ℓ := L.mkContinuous C hv
  let R := InnerProductSpace.toDual ℝ X
  let z := R.symm ℓ
  refine ⟨z,fun m => ?_⟩
  have hm (x : X) : m x = ⟪x,R.symm m⟫ := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply.symm
  simp_rw [hm]
  rw [show ⟪z,R.symm m⟫ = v (R.symm m) from InnerProductSpace.toDual_symm_apply]
  exact hv' (R.symm m)

end Diffuse.Capacity


end JSPPenrose.BrayHalf

