import JSPPenrose.ScalarCorrectionBounds

/-! Products with a fixed test function and bounds for translation and first moments on a common compact set. -/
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

variable {K : Set E} {F : T → Source} {g : Source}

theorem Estimate.mul_test {u : T → E → ℝ} (h : Estimate B u) {a : E → ℝ}
    (ha : Continuous a) (hc : HasCompactSupport a) :
    Estimate B (fun r x => a x * u r x) := by
  refine Estimate.localize (K := tsupport a) ?_ (Estimate.mul_on hc ha h) ?_
  · intro r x hx
    by_contra hn
    exact hx (subset_tsupport a (left_ne_zero_of_mul hn))
  · intro r x hx
    simp only [indicator_of_mem hx]

theorem Jet.mul_test {u : T → E → ℝ} {n : ℕ} (h : Jet B n u) {a : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    Jet B n (fun r x => a x * u r x) := by
  induction n generalizing a u with
  | zero => exact ⟨fun r => ha.mul (h.smooth r),h.bound.mul_test ha.continuous hc⟩
  | succ n ih =>
    refine ⟨fun r => ha.mul (h.smooth r),h.bound.mul_test ha.continuous hc, fun i => ?_⟩
    have h₁ := ih h.prev (smooth_partial ha i) (hc.fderiv_apply ℝ (spatialDirection i))
    have h₂ := ih (h.part i) ha hc
    exact (h₁.add h₂).congr fun r x => (part_mul ha (h.smooth r) i x).symm

abbrev Size (B a : T → ℝ) : Prop := Estimate B (fun r (_ : E) => a r)

theorem size_jet {a : T → ℝ} (h : Size B a) (n : ℕ) :
    Jet B n (fun r (_ : E) => a r) := by
  cases n with
  | zero => exact ⟨fun _ => contDiff_const,h⟩
  | succ n => exact ⟨fun _ => contDiff_const,h,
      fun i => Jet.zero.congr fun r x => (partialDerivative_const i (a r) x).symm⟩

theorem size_mul {a : T → ℝ} (h : Size B a) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) :
    Jet B n (fun r x => a r * f x) :=
  ((size_jet h n).mul_test hf hc).congr fun _ _ => mul_comm _ _

theorem integral_size {u : T → E → ℝ} (hk : IsCompact K) (h : Estimate B u)
    (hs : ∀ r x, x ∉ K → u r x = 0) : Size B (fun r => ∫ x, u r x) := by
  obtain ⟨C,hc,hu⟩ := h
  refine ⟨C * volume.real K,by positivity,?_⟩
  intro r _
  change |∫ x, u r x| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hs r),← Real.norm_eq_abs]
  have hm (x : E) (_hx : x ∈ K) : ‖u r x‖ ≤ C * |B r| := by
    rw [Real.norm_eq_abs]
    exact hu r x
  exact (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top hm).trans (le_of_eq (by ring))

theorem Source.total_size (hk : IsCompact K) (hs : ∀ r, tsupport (F r).fn ⊆ K)
    (h : Estimate B (fun r => (F r).fn)) : Size B (fun r => (F r).total) :=
  integral_size hk h fun r _ hx => not_ne_iff.mp fun hn => hx (hs r (subset_tsupport _ hn))

theorem Source.moment_size (hk : IsCompact K) (hs : ∀ r, tsupport (F r).fn ⊆ K)
    (h : Estimate B (fun r => (F r).fn)) (i : I) : Size B (fun r => (F r).moment i) := by
  have hz (r : T) (x : E) (hx : x ∉ K) : x i * F r x = 0 := by
    by_contra hn
    exact hx (hs r (subset_tsupport _ (right_ne_zero_of_mul hn)))
  refine integral_size hk (Estimate.localize hz (Estimate.mul_on hk
    (smooth_component i).continuous h) ?_) hz
  intro r x hx
  simp only [indicator_of_mem hx]

end JSPPenrose.RestCorrection
