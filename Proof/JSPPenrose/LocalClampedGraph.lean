module

public import JSPPenrose.LocalPositivePartTest

/-!
An interval truncation of an existing local weak-gradient graph. Its
values lie between zero and one, and its gradient is supported in the
corresponding level band up to its upper endpoint.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev

def intervalClamp (lower upper value : ℝ) : ℝ :=
  (upper - lower)⁻¹ * min (max (value - lower) 0) (upper - lower)

theorem intervalClamp_eq_zero {lower upper value : ℝ} (hgap : lower < upper)
    (hvalue : value ≤ lower) : intervalClamp lower upper value = 0 := by
  simp only [intervalClamp, max_eq_right (by linarith : value - lower ≤ 0),
    min_eq_left (sub_pos.mpr hgap).le, mul_zero]

theorem intervalClamp_eq_one {lower upper value : ℝ} (hgap : lower < upper)
    (hvalue : upper ≤ value) : intervalClamp lower upper value = 1 := by
  have hpositive : 0 ≤ value - lower := by linarith
  rw [intervalClamp, max_eq_left hpositive, min_eq_right (by linarith)]
  exact inv_mul_cancel₀ (sub_pos.mpr hgap).ne'

theorem intervalClamp_bounds {lower upper value : ℝ} (hgap : lower < upper) :
    0 ≤ intervalClamp lower upper value ∧ intervalClamp lower upper value ≤ 1 := by
  have hpositive := sub_pos.mpr hgap
  constructor
  · exact mul_nonneg (inv_pos.mpr hpositive).le
      (le_min (le_max_right _ _) hpositive.le)
  · calc
      intervalClamp lower upper value ≤ (upper - lower)⁻¹ * (upper - lower) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_pos.mpr hpositive).le
      _ = 1 := inv_mul_cancel₀ hpositive.ne'

theorem intervalClamp_interior_iff {lower upper value : ℝ} (hgap : lower < upper) :
    (0 < intervalClamp lower upper value ∧ intervalClamp lower upper value < 1) ↔
      lower < value ∧ value < upper := by
  have hpositive := sub_pos.mpr hgap
  constructor
  · intro hvalue
    constructor
    · by_contra h
      have hzero := intervalClamp_eq_zero hgap (le_of_not_gt h)
      linarith
    · by_contra h
      have hone := intervalClamp_eq_one hgap (le_of_not_gt h)
      linarith
  · rintro ⟨hlower, hupper⟩
    have hvalue : intervalClamp lower upper value = (value - lower) / (upper - lower) := by
      rw [intervalClamp, max_eq_left (sub_pos.mpr hlower).le,
        min_eq_left (by linarith), div_eq_inv_mul]
    rw [hvalue]
    exact ⟨div_pos (sub_pos.mpr hlower) hpositive,
      (div_lt_one hpositive).mpr (by linarith)⟩

theorem exists_local_interval_clamp
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (lower upper : ℝ) (hgap : lower < upper) :
    ∃ clamped : H1amb region, clamped ∈ W12 region ∧
      (clamped 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
        (fun point => intervalClamp lower upper (graph 0 point)) ∧
      ∀ index : Fin dimension, (clamped index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] (fun point =>
          if lower < graph 0 point then
            if upper < graph 0 point then 0 else (upper - lower)⁻¹ * graph index.succ point
          else 0) := by
  obtain ⟨positive, hpositive, hpositiveValue, hpositiveGradient⟩ :=
    exists_local_positive_part hregion graph hgraph lower
  obtain ⟨excess, hexcess, hexcessValue, hexcessGradient⟩ :=
    exists_local_positive_part hregion positive hpositive (upper - lower)
  let clamped : H1amb region := (upper - lower)⁻¹ • (positive - excess)
  have hclamped : clamped ∈ W12 region :=
    (W12 region).smul_mem _ ((W12 region).sub_mem hpositive hexcess)
  refine ⟨clamped, hclamped, ?_, ?_⟩
  · filter_upwards [hpositiveValue, hexcessValue,
      Lp.coeFn_smul (upper - lower)⁻¹ (positive 0 - excess 0),
      Lp.coeFn_sub (positive 0) (excess 0)] with point hfirst hsecond hscale hsubtract
    change ((upper - lower)⁻¹ • (positive 0 - excess 0)) point = _
    rw [hscale, Pi.smul_apply, smul_eq_mul, hsubtract, Pi.sub_apply, hsecond, hfirst]
    rw [intervalClamp]
    congr 1
    by_cases hlarge : upper - lower ≤ max (graph 0 point - lower) 0
    · rw [max_eq_left (show 0 ≤ max (graph 0 point - lower) 0 - (upper - lower) by linarith),
        min_eq_right hlarge]
      ring
    · rw [max_eq_right (show max (graph 0 point - lower) 0 - (upper - lower) ≤ 0 by linarith),
        min_eq_left (le_of_not_ge hlarge), sub_zero]
  · intro index
    filter_upwards [hpositiveValue, hpositiveGradient index, hexcessGradient index,
      Lp.coeFn_smul (upper - lower)⁻¹ (positive index.succ - excess index.succ),
      Lp.coeFn_sub (positive index.succ) (excess index.succ)]
      with point hvalue hfirst hsecond hscale hsubtract
    change ((upper - lower)⁻¹ • (positive index.succ - excess index.succ)) point = _
    rw [hscale, Pi.smul_apply, smul_eq_mul, hsubtract, Pi.sub_apply, hsecond, hvalue, hfirst]
    by_cases hlower : lower < graph 0 point
    · have hnonnegative : 0 ≤ graph 0 point - lower := (sub_pos.mpr hlower).le
      rw [if_pos hlower, max_eq_left hnonnegative]
      by_cases hupper : upper < graph 0 point
      · rw [if_pos hupper, if_pos (by linarith : upper - lower < graph 0 point - lower)]
        simp only [sub_self, mul_zero, if_pos hlower]
      · rw [if_neg hupper, if_neg (by linarith : ¬upper - lower < graph 0 point - lower)]
        simp only [sub_zero, if_pos hlower]
    · rw [if_neg hlower, max_eq_right (by linarith : graph 0 point - lower ≤ 0),
        if_neg (by linarith : ¬upper - lower < 0)]
      simp only [sub_zero, mul_zero, if_neg hlower]

end

end JSPPenrose.NonlinearEvans
