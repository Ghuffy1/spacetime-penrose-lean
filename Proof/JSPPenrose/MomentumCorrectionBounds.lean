import JSPPenrose.SourceEstimates

/-! A uniform first-derivative estimate for the symmetric momentum correction with a varying source. -/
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

variable {V : T → I → Source}

theorem lift_jet {n : ℕ} {A : T → I → Field}
    (h : ∀ i, JetField B (n+1) (fun r => A r i)) :
    JetField B n (fun r => liftStress (A r)) := by
  intro i j
  exact Jet.sum (s := Finset.univ) fun k =>
    (((h i j k).part k).add ((h j i k).part k)).sub ((h k i j).part k)

theorem centered_size (hk : IsCompact K) (hs : ∀ r i, tsupport (V r i).fn ⊆ K)
    (h : ∀ i, Estimate B (fun r => (V r i).fn)) (i j : I) :
    Size B (fun r => centered (V r) i j) := by
  have hm (a b : I) : Size B (fun r => (V r a).moment b) :=
    Source.moment_size hk (fun r => hs r a) (h a) b
  apply (((hm i j).add (hm j i)).const_mul (1/2)).congr
  intro r x
  unfold centered
  ring

theorem momentum_jet (hk : IsCompact K) (hs : ∀ r i, tsupport (V r i).fn ⊆ K)
    (hg : tsupport g.fn ⊆ K) (h : ∀ i, Jet B 1 (fun r => (V r i).fn)) :
    JetField B 1 (fun r => vectorCorrection (V r) g) := by
  have hr (i : I) : JetField B 2 (fun r => rows (V r) g i) :=
    Source.stress_jet hk (fun r => hs r i) hg (h i)
  have hw : JetField B 1 (fun r => vectorStress (V r) g) := by
    intro i j
    exact (lift_jet hr i j).sub
      (size_mul (centered_size hk hs (fun k => (h k).bound) i j) g.smooth g.compact 1)
  exact hw.trace _

end JSPPenrose.RestCorrection
