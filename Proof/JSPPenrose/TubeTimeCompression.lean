import JSPPenrose.FaceNormalTube

/-! A smooth compression of the whole time line into a small interval preserves the value and velocity at zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {v R : ℝ}

def timeBend (v t : ℝ) : ℝ := v * Real.arctan (t/v)
def timeUnbend (v t : ℝ) : ℝ := v * Real.tan (t/v)
def bendTarget (v : ℝ) : Set ℝ :=
  {t | t/v ∈ Ioo (-(Real.pi/2)) (Real.pi/2)}

theorem timeBend_smooth (v : ℝ) : ContDiff ℝ ∞ (timeBend v) :=
  contDiff_const.mul ((contDiff_id.div_const v).arctan)

theorem timeUnbend_smooth (v : ℝ) :
    ContDiffOn ℝ ∞ (timeUnbend v) (bendTarget v) := by
  intro t ht
  have hv := (Real.cos_pos_of_mem_Ioo (x:=t/v) ht).ne'
  exact (contDiffAt_const.mul ((Real.contDiffAt_tan.mpr hv).comp t
    (contDiffAt_id.div_const v))).contDiffWithinAt

theorem timeBend_zero (v : ℝ) : timeBend v 0 = 0 := by simp [timeBend]

theorem timeBend_derivative (hv : 0 < v) : HasDerivAt (timeBend v) 1 0 := by
  have h := ((Real.hasDerivAt_arctan (0 / v)).comp 0
    ((hasDerivAt_id' (0:ℝ)).div_const v)).const_mul v
  unfold timeBend
  simpa [Function.comp_def,hv.ne'] using h

def bendChart (v : ℝ) (hv : 0 < v) : OpenPartialHomeomorph ℝ ℝ where
  toFun := timeBend v
  invFun := timeUnbend v
  source := univ
  target := bendTarget v
  map_source' t _ := by
    change v * Real.arctan (t/v) / v ∈ Ioo _ _
    rw [mul_div_cancel_left₀ _ hv.ne']
    exact Real.arctan_mem_Ioo _
  map_target' _ _ := mem_univ _
  left_inv' t _ := by
    unfold timeUnbend timeBend
    rw [mul_div_cancel_left₀ _ hv.ne',Real.tan_arctan,mul_div_cancel₀ _ hv.ne']
  right_inv' t ht := by
    unfold timeUnbend timeBend
    rw [mul_div_cancel_left₀ _ hv.ne',Real.arctan_tan ht.1 ht.2,mul_div_cancel₀ _ hv.ne']
  open_source := isOpen_univ
  open_target := isOpen_Ioo.preimage (continuous_id.div_const v)
  continuousOn_toFun := (timeBend_smooth v).continuous.continuousOn
  continuousOn_invFun := (timeUnbend_smooth v).continuousOn

theorem timeBend_small (hv : 0 < v) (hR : v * (Real.pi/2) ≤ R) (t : ℝ) :
    |timeBend v t| < R := by
  rw [timeBend,abs_mul,abs_of_pos hv]
  exact (mul_lt_mul_of_pos_left (abs_lt.mpr (Real.arctan_mem_Ioo _)) hv).trans_le hR

end JSPPenrose.FixedProfileJet.ExhaustionData
