import JSPPenrose.TerminalWindow

/-! The time stretch gives a smooth increasing diffeomorphism of the line fixing the chosen slice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


theorem stretchTime.surjective (C u : ℝ) : Function.Surjective (stretchTime C u) := by
  let g := fun t => stretchTime C u t - t
  have hd (t : ℝ) : HasDerivAt g (stretchSpeed C t - 1) t :=
    (stretchTime.derivative C u t).sub (hasDerivAt_id' t)
  have hm : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    nlinarith only [stretchSpeed.sq C t, stretchSpeed.positive C t,
      sq_nonneg (C*deriv terminalWindow t)]
  intro y
  have h₀ := hm (min_le_left u y)
  have h₁ := hm (le_max_left u y)
  unfold g at h₀ h₁
  rw [stretchTime.fixed] at h₀ h₁
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc
    ((min_le_left u y).trans (le_max_left u y))
    (stretchTime.smooth C u).continuous.continuousOn
    (show y ∈ Icc (stretchTime C u (min u y)) (stretchTime C u (max u y)) from
      ⟨by linarith only [h₀,min_le_right u y],by linarith only [h₁,le_max_right u y]⟩)
  exact ⟨z,hz⟩

def stretchHomeo (C u : ℝ) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective _ (stretchTime.monotone_strict C u)
    (stretchTime.surjective C u)).toHomeomorph

theorem stretchHomeo.value (C u t : ℝ) : stretchHomeo C u t = stretchTime C u t := rfl

theorem stretchHomeo.smooth_back (C u : ℝ) :
    ContDiff ℝ (⊤:ℕ∞) (stretchHomeo C u).symm := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let L := (stretchHomeo C u).toOpenPartialHomeomorph
  exact L.contDiffAt_symm_deriv (stretchSpeed.positive C (L.symm t)).ne'
    (mem_univ t) (stretchTime.derivative C u _) (stretchTime.smooth C u).contDiffAt

end JSPPenrose.FixedProfileJet.ExhaustionData
