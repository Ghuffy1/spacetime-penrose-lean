import JSPPenrose.CorrectionEstimate

/-! Boundedness of the segment average from the finite volume of the common support and the bounded half-interval Jacobian. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {K : Set E} {D : T → Density}

theorem Density.OnPairs.tangent {d : Density} (hd : d.OnPairs K)
    (hk : IsClosed K) (v : E × E) : (d.tangent v).OnPairs K := by
  have he : tsupport d.fn ⊆ K ×ˢ K := by
    refine closure_minimal ?_ (hk.prod hk)
    intro p hp
    exact hd p.1 p.2 hp
  intro x z h
  change (x,z) ∈ K ×ˢ K
  apply he
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro e
  apply h
  change fderiv ℝ d.fn (x,z) v = 0
  rw [e]
  rfl

theorem Density.OnPairs.vanish {d : Density} (hd : d.OnPairs K)
    (p : E × E) (hp : p ∉ K ×ˢ K) : d p = 0 := by
  by_contra h
  exact hp (hd _ _ h)

theorem push_estimate (hk : IsCompact K) (hs : ∀ r, (D r).OnPairs K)
    (h : Estimate B (fun r => (D r).fn)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r t y, t ∈ Icc (0:ℝ) (1/2) → |(D r).push t y| ≤ C * |B r| := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨(2^3*C)*volume.real K,by positivity,?_⟩
  intro r t y ht
  have e : (D r).push t y = ∫ x in K, (D r).kernel t y x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra ha
    exact hx ((hs r x (Density.tip t y x) (right_ne_zero_of_mul ha)).1)
  have hu (x : E) (_hx : x ∈ K) : ‖(D r).kernel t y x‖ ≤ 2^3 * (C * |B r|) := by
    rw [Density.kernel,Real.norm_eq_abs,abs_mul,abs_pow]
    obtain ⟨hl,hu⟩ := stretch_range ht
    rw [abs_of_nonneg (by linarith : 0 ≤ stretch t)]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hu _) (h r _)
      (abs_nonneg _) (by norm_num)
  rw [e,←Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top hu).trans
  exact le_of_eq (by ring)

theorem avg_estimate (hk : IsCompact K) (hs : ∀ r, (D r).OnPairs K)
    (h : Estimate B (fun r => (D r).fn)) {w : ℝ → ℝ} (hw : Continuous w) :
    Estimate B (fun r => (D r).avg w) := by
  obtain ⟨C,hc,h⟩ := push_estimate hk hs h
  obtain ⟨L,hl⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
    hw.continuousOn
  refine ⟨|L| * C * |1/2 - 0|,by positivity,?_⟩
  intro r y
  have hm (s : ℝ) (hs : s ∈ uIoc (0:ℝ) (1/2)) :
      ‖w s * (D r).push s y‖ ≤ |L| * (C * |B r|) := by
    rw [uIoc_of_le (by norm_num)] at hs
    have ht := Ioc_subset_Icc_self hs
    rw [norm_mul,Real.norm_eq_abs ((D r).push _ _)]
    exact mul_le_mul ((hl s ht).trans (le_abs_self _)) (h r s y ht)
      (abs_nonneg _) (abs_nonneg _)
  change |(D r).avg w y| ≤ _
  rw [Density.avg,←Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hm).trans (le_of_eq (by ring))

end JSPPenrose.RestCorrection
