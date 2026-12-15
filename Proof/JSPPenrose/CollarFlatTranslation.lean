import JSPPenrose.StretchHomeomorphism

/-! An increasing diffeomorphism that translates the far negative interval by minus one and fixes a neighborhood of the nonnegative half-line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


def flatShift (c t : ℝ) := t - 1 + Real.smoothTransition ((2*t+2*c)/c)

theorem flatShift.smooth (c : ℝ) : ContDiff ℝ (⊤:ℕ∞) (flatShift c) :=
  (contDiff_id.sub contDiff_const).add (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).div_const c))

variable {c t : ℝ}

theorem flatShift.outer (hc : 0 < c) (ht : -(c/2) ≤ t) : flatShift c t = t := by
  have h : 1 ≤ (2*t+2*c)/c := (le_div_iff₀ hc).mpr (by linarith)
  rw [flatShift,Real.smoothTransition.one_of_one_le h]
  ring

theorem flatShift.inner (hc : 0 < c) (ht : t ≤ -c) : flatShift c t = t - 1 := by
  have h : (2*t+2*c)/c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
  rw [flatShift,Real.smoothTransition.zero_of_nonpos h,add_zero]

theorem flatShift.positive (hc : 0 < c) (t : ℝ) : 0 < deriv (flatShift c) t := by
  let f := fun x => Real.smoothTransition ((2*x+2*c)/c)
  have hf : Monotone f := by
    intro u v huv
    apply Real.smoothTransition.monotone
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  have hfd : ContDiff ℝ (⊤:ℕ∞) f :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).add contDiff_const).div_const c)
  have hd : HasDerivAt (flatShift c) (1 + deriv f t) t :=
    ((hasDerivAt_id' t).sub_const 1).add ((hfd.differentiable (by simp) t).hasDerivAt)
  rw [hd.deriv]
  exact add_pos_of_pos_of_nonneg zero_lt_one hf.deriv_nonneg

theorem flatShift.surjective (c : ℝ) : Function.Surjective (flatShift c) := by
  intro y
  have h₀ : flatShift c y ≤ y := by
    unfold flatShift
    linarith only [Real.smoothTransition.le_one ((2*y+2*c)/c)]
  have h₁ : y ≤ flatShift c (y+1) := by
    unfold flatShift
    linarith only [Real.smoothTransition.nonneg ((2*(y+1)+2*c)/c)]
  obtain ⟨z,_,he⟩ := intermediate_value_Icc (show y ≤ y+1 by linarith)
    (flatShift.smooth c).continuous.continuousOn
    (show y ∈ Icc (flatShift c y) (flatShift c (y+1)) from ⟨h₀,h₁⟩)
  exact ⟨z,he⟩

def flatShift.homeo (hc : 0 < c) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective _ (strictMono_of_deriv_pos (flatShift.positive hc))
    (flatShift.surjective c)).toHomeomorph

theorem flatShift.back (hc : 0 < c) :
    ContDiff ℝ (⊤:ℕ∞) (flatShift.homeo hc).symm := by
  rw [contDiff_iff_contDiffAt]
  intro u
  let L := (flatShift.homeo hc).toOpenPartialHomeomorph
  exact L.contDiffAt_symm_deriv (flatShift.positive hc (L.symm u)).ne'
    (mem_univ u) (((flatShift.smooth c).differentiable (by simp) _).hasDerivAt)
      (flatShift.smooth c).contDiffAt

end JSPPenrose.FixedProfileJet.ExhaustionData
