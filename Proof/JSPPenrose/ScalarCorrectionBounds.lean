import JSPPenrose.HalfSegmentBounds

/-! Uniform second derivatives of the scalar correction from one derivative of the varying compact source. -/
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

def JetField (B : T → ℝ) (n : ℕ) (A : T → Field) : Prop :=
  ∀ i j, Jet B n (fun r => A r i j)

theorem JetField.trace {A : T → Field} {n : ℕ} (h : JetField B n A) (c : ℝ) :
    JetField B n (fun r => traceChange c (A r)) := by
  intro i j
  have ht : Jet B n (fun r => traceFlat (A r)) :=
    Jet.sum (F := fun k r => A r k k) (fun k => h k k)
  by_cases he : i = j
  · exact ((h i j).sub (ht.const_mul c)).congr fun r x => by simp [traceChange,he]
  · exact (h i j).congr fun r x => by simp [traceChange,he]

theorem Source.early_factor (hF : ∀ r, tsupport (F r).fn ⊆ K) (hg : tsupport g.fn ⊆ K) :
    Factored K (ContinuousLinearMap.fst ℝ E E) F (fun r => (F r).joint g) := by
  refine ⟨fun r => (F r).onPairs g (hF r) hg,fun p => g p.2,
    g.smooth.comp contDiff_snd,fun r p => ?_⟩
  exact mul_comm _ _

theorem Source.late_factor (hF : ∀ r, tsupport (F r).fn ⊆ K) (hg : tsupport g.fn ⊆ K) :
    Factored K (ContinuousLinearMap.snd ℝ E E) F (fun r => ((F r).joint g).flip) := by
  refine ⟨fun r => ((F r).onPairs g (hF r) hg).flip,fun p => g p.1,
    g.smooth.comp contDiff_fst,fun r p => ?_⟩
  exact mul_comm _ _

theorem Source.stress_jet (hk : IsCompact K) (hF : ∀ r, tsupport (F r).fn ⊆ K)
    (hg : tsupport g.fn ⊆ K) (h : Jet B 1 (fun r => (F r).fn)) :
    JetField B 2 (fun r => ((F r).joint g).stress) := by
  intro i j
  have h₁ := (((early_factor hF hg).vel i).vel j).avg_early hk h.bound
    (w := fun s => 1-s) (by fun_prop) 2
  have h₂ := (((late_factor hF hg).vel i).vel j).avg_late hk h
  exact h₁.add h₂

theorem Source.scalar_jet (hk : IsCompact K) (hF : ∀ r, tsupport (F r).fn ⊆ K)
    (hg : tsupport g.fn ⊆ K) (h : Jet B 1 (fun r => (F r).fn)) :
    JetField B 2 (fun r => (F r).correction g) :=
  (Source.stress_jet hk hF hg h).trace _

end JSPPenrose.RestCorrection
