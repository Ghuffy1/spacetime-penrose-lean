import JSPPenrose.ConstraintLinearity
import JSPPenrose.ShellLinearEstimates

/-! Control of the spatial jets of a blend on the entire fixed comparison annulus. -/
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

variable {f g : T → E → ℝ}

variable {K : Set E} {n : ℕ}

theorem EstimateOn.mul (h : EstimateOn B K f) {a : E → ℝ}
    (ha : Continuous a) (hk : IsCompact K) :
    EstimateOn B K (fun r x => a x * f r x) := by
  obtain ⟨C,hc,hu⟩ := h
  obtain ⟨L,hl⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨|L| * C,by positivity,fun r x => ?_⟩
  dsimp only
  rw [abs_mul,mul_assoc]
  have he : |a x| ≤ L := by simpa using hl x x.property
  exact mul_le_mul (he.trans (le_abs_self _)) (hu r x) (abs_nonneg _) (abs_nonneg _)

theorem ShellJet.add (h : ShellJet B K n f) (k : ShellJet B K n g) :
    ShellJet B K n (fun r z => f r z + g r z) := by
  induction n generalizing f g with
  | zero => exact ⟨fun r => (h.smooth r).add (k.smooth r),h.bound.add k.bound⟩
  | succ n ih =>
    exact ⟨fun r => (h.smooth r).add (k.smooth r),h.bound.add k.bound,fun i =>
      (ih (h.part i) (k.part i)).congr fun r x => (part_add (h.smooth r) (k.smooth r) i x).symm⟩

theorem ShellJet.mul (h : ShellJet B K n f) {a : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hk : IsCompact K) :
    ShellJet B K n (fun r x => a x * f r x) := by
  induction n generalizing f a with
  | zero => exact ⟨fun r => ha.mul (h.smooth r),EstimateOn.mul h.bound ha.continuous hk⟩
  | succ n ih =>
    refine ⟨fun r => ha.mul (h.smooth r),EstimateOn.mul h.bound ha.continuous hk,fun i => ?_⟩
    exact ((ih h.prev (smooth_partial ha i)).add (ih (h.part i) ha)).congr
      fun r x => (part_mul ha (h.smooth r) i x).symm

theorem ShellJet.restrict (h : ShellJet B K n f) {L : Set E} (e : L ⊆ K) :
    ShellJet B L n f := by
  induction n generalizing f with
  | zero => exact ⟨h.smooth,h.bound.comp (Set.inclusion e)⟩
  | succ n ih => exact ⟨h.smooth,h.bound.comp (Set.inclusion e),fun i => ih (h.part i)⟩

end JSPPenrose.RestCorrection
