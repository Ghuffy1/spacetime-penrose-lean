import JSPPenrose.ActualConformalFamily
import JSPPenrose.PenroseAreaComparison

/-! Removing the future timelike restriction by an affine increase in energy at fixed momentum. The limit at the null threshold includes zero enclosing area. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


theorem strict_timelike_limit {E P c A : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → P < E + t*c → A ≤ invariantMass (E+t*c) P) :
    A ≤ invariantMass E P ∧ (0 < A → P < E) := by
  have hb (t : ℝ) (ht : 0 ≤ t) (ht' : P ≤ E + t*c) :
      A ≤ invariantMass (E+t*c) P := by
    have H : Continuous (fun s : ℝ => invariantMass (E+s*c) P) := by
      unfold invariantMass
      fun_prop
    apply ge_of_tendsto ((H.tendsto t).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hlt : t < s := hs
    exact h s (ht.trans_lt hlt) (ht'.trans_lt (add_lt_add_right
      (mul_lt_mul_of_pos_right hlt hc) E))
  rcases lt_or_ge P E with hh|hh
  · simpa only [zero_mul,add_zero] using
      And.intro (hb 0 le_rfl (by simpa using hh.le)) (fun _ : 0 < A => hh)
  let t := (P-E)/c
  have ht : E + t*c = P := by dsimp [t]; rw [div_mul_cancel₀ _ hc.ne']; ring
  have ha := hb t (div_nonneg (sub_nonneg.mpr hh) hc.le) ht.ge
  rw [ht,invariantMass,sub_self,Real.sqrt_zero] at ha
  exact ⟨ha.trans (Real.sqrt_nonneg _),fun hp => (hp.not_ge ha).elim⟩


open AsymptoticEnd
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data D : SmoothInitialData M}
    {e : AsymptoticEnd M}
local notation "𝓓" => M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M

variable [T2Space M]

structure StrictTimelike (data : SmoothInitialData M) (e : AsymptoticEnd M)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data)) : Prop where
  boundary : ((𝓡∂ 3).boundary M).Nonempty
  complete : data.IsComplete
  decay : e.HasRequiredDecay data
  integrable : data.HasIntegrableConstraints
  strict : ∀ x, Real.sqrt (data.intrinsicMomentumNormSq x) < data.intrinsicEnergyDensity x
  trapped : ∃ signs : ConnectedComponents (BoundaryPoint M) → HorizonSign,
    ∀ x : BoundaryPoint M,
      data.boundaryUnitNormal.nullExpansion (signs (ConnectedComponents.mk x)) x < 0
  timelike : ‖q.momentum‖ < q.energy

theorem empty_boundary_radius (data : SmoothInitialData M)
    (he : (𝓡∂ 3).boundary M = ∅) : penroseAreaRadius data.minimumSmoothEnclosingArea = 0 := by
  have h : data.minimumSmoothEnclosingArea = 0 := by
    refine le_antisymm ?_ data.minimumSmoothEnclosingArea_nonneg
    have ht := data.minimumSmoothEnclosingArea_le_previous
    rw [data.minimumEnclosingArea_of_empty_boundary he] at ht
    exact ht
  rw [h,penroseAreaRadius,zero_div,Real.sqrt_zero]

end JSPPenrose.FixedProfileJet.ExhaustionData
