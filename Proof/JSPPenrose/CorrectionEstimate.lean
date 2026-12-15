import JSPPenrose.SegmentMomentum

/-! Uniform estimates on arbitrary parameter families, with a common size function. The bound is uniform over the entire spatial variable. -/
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

def Estimate {T X : Type*} (B : T → ℝ) (u : T → X → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r x, |u r x| ≤ C * |B r|

variable {T X Y : Type*} {B : T → ℝ} {u v : T → X → ℝ}

theorem Estimate.congr (hu : Estimate B u) (e : ∀ r x, u r x = v r x) :
    Estimate B v := by
  have : u = v := funext fun r => funext (e r)
  exact this ▸ hu

theorem Estimate.comp (hu : Estimate B u) (p : Y → X) :
    Estimate B (fun r y => u r (p y)) := by
  obtain ⟨C,hc,h⟩ := hu
  exact ⟨C,hc,fun r y => h r (p y)⟩

theorem Estimate.add (hu : Estimate B u) (hv : Estimate B v) :
    Estimate B (fun r x => u r x + v r x) := by
  obtain ⟨C,hc,h⟩ := hu
  obtain ⟨D,hd,h'⟩ := hv
  refine ⟨C+D,add_nonneg hc hd,fun r x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h r x) (h' r x))

theorem Estimate.sub (hu : Estimate B u) (hv : Estimate B v) :
    Estimate B (fun r x => u r x - v r x) := by
  obtain ⟨C,hc,h⟩ := hu
  obtain ⟨D,hd,h'⟩ := hv
  refine ⟨C+D,add_nonneg hc hd,fun r x => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h r x) (h' r x))

theorem Estimate.const_mul (hu : Estimate B u) (a : ℝ) :
    Estimate B (fun r x => a * u r x) := by
  obtain ⟨C,hc,h⟩ := hu
  refine ⟨|a| * C,by positivity,fun r x => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h r x) (abs_nonneg _)

theorem Estimate.zero : Estimate B (fun _ (_ : X) => 0) :=
  ⟨0,le_rfl,by simp⟩

theorem Estimate.sum {α : Type*} {s : Finset α} {F : α → T → X → ℝ}
    (h : ∀ i, Estimate B (F i)) : Estimate B (fun r x => ∑ i ∈ s, F i r x) := by
  unfold Estimate at h
  choose C hc hb using h
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg fun i _ => hc i,fun r x => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i r x)

theorem Estimate.localize {K : Set X}
    (hv : ∀ r x, x ∉ K → v r x = 0)
    (hu : Estimate B u) (he : ∀ r x, x ∈ K → u r x = v r x) : Estimate B v := by
  obtain ⟨C,hc,h⟩ := hu
  refine ⟨C,hc,fun r x => ?_⟩
  by_cases hx : x ∈ K
  · rw [← he _ _ hx]
    exact h r x
  rw [hv r x hx, abs_zero]
  positivity

theorem Estimate.mul_on [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {a : X → ℝ} (ha : Continuous a) (hu : Estimate B u) :
    Estimate B (fun r x => K.indicator (fun z => a z * u r z) x) := by
  obtain ⟨L,hl⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨C,hc,h⟩ := hu
  refine ⟨|L| * C,by positivity,fun r x => ?_⟩
  dsimp only
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,abs_mul,mul_assoc]
    have hL : |a x| ≤ L := by simpa only [Real.norm_eq_abs] using hl x hx
    exact mul_le_mul (hL.trans (le_abs_self _)) (h r x)
      (abs_nonneg _) (abs_nonneg _)
  rw [indicator_of_notMem hx,abs_zero]
  positivity

end JSPPenrose.RestCorrection
