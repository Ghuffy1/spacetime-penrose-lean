import JSPPenrose.SourceEstimates

/-! Uniform coordinate derivative estimates restricted to a set, with no bounds away from that set. -/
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

abbrev EstimateOn (B : T → ℝ) (K : Set E) (u : T → E → ℝ) :=
  Estimate B (fun r (x : K) => u r x.val)

def ShellJet (B : T → ℝ) (K : Set E) : ℕ → (T → E → ℝ) → Prop
  | 0, u => (∀ r, ContDiff ℝ ∞ (u r)) ∧ EstimateOn B K u
  | n+1, u => (∀ r, ContDiff ℝ ∞ (u r)) ∧ EstimateOn B K u ∧
      ∀ i, ShellJet B K n (fun r => ∂ₑ i (u r))

variable {n : ℕ} {K : Set E}

theorem ShellJet.smooth (h : ShellJet B K n f) (r : T) : ContDiff ℝ ∞ (f r) := by
  cases n <;> exact h.1 r

theorem ShellJet.bound (h : ShellJet B K n f) : EstimateOn B K f := by
  cases n with
  | zero => exact h.2
  | succ => exact h.2.1

theorem ShellJet.part (h : ShellJet B K (n+1) f) (i : I) :
    ShellJet B K n (fun r => ∂ₑ i (f r)) := h.2.2 i

theorem ShellJet.prev (h : ShellJet B K (n+1) f) : ShellJet B K n f := by
  induction n generalizing f with
  | zero => exact ⟨h.smooth,h.bound⟩
  | succ n ih => exact ⟨h.smooth,h.bound,fun i => ih (h.part i)⟩

theorem EstimateOn.test (h : EstimateOn B K f) {a : E → ℝ} (ha : Continuous a)
    (hc : HasCompactSupport a) (hs : tsupport a ⊆ K) : Estimate B (fun r x => a x * f r x) := by
  obtain ⟨L,hl⟩ := (show IsCompact (tsupport a) from hc).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨C,hc,h⟩ := h
  refine ⟨|L| * C,by positivity,?_⟩
  intro r x
  by_cases hx : a x = 0
  · simp [hx]
    positivity
  have ht := subset_tsupport a hx
  have hb : |a x| ≤ L := by simpa using hl x ht
  dsimp only
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (hb.trans (le_abs_self _)) (h r ⟨x,hs ht⟩) (abs_nonneg _) (abs_nonneg _)

theorem partial_support (f : E → ℝ) (i : I) : tsupport (∂ₑ i f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro e
  apply hx
  simp [partialDerivative,e]

theorem ShellJet.test (h : ShellJet B K n f) {a : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hs : tsupport a ⊆ K) :
    Jet B n (fun r x => a x * f r x) := by
  induction n generalizing a f with
  | zero => exact ⟨fun r => ha.mul (h.smooth r),EstimateOn.test h.bound ha.continuous hc hs⟩
  | succ n ih =>
    refine ⟨fun r => ha.mul (h.smooth r),EstimateOn.test h.bound ha.continuous hc hs,fun i => ?_⟩
    have h₁ := ih h.prev (smooth_partial ha i) (hc.fderiv_apply ℝ (spatialDirection i))
      ((partial_support a i).trans hs)
    have h₂ := ih (h.part i) ha hc hs
    exact (h₁.add h₂).congr fun r x => (part_mul ha (h.smooth r) i x).symm

end JSPPenrose.RestCorrection
