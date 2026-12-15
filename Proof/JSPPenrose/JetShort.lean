import JSPPenrose.JetGerm
import JSPPenrose.JetTransport

/-! Every smooth coefficient gives a smooth transport near a constant path. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 256
local notation "I" => Set.Icc (0:ℝ) 1
local notation "π₁" => Set.projIcc (0:ℝ) 1 zero_le_one

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E →L[ℝ] A} {x y v : E}
local notation "D" => fderiv ℝ


theorem short_transport [FiniteDimensional ℝ E] (h : ContDiff ℝ ∞ B) (a : E) :
    Nonempty (Transport B a) := by
  have h₁ : ∀ᶠ p in 𝓝 (a,(0:E)), ContDiffAt ℝ ∞ (solve h) p := by
    filter_upwards [(good_open h).mem_nhds (good_zero h a)] with p hp
    exact solve_regular h hp
  obtain ⟨W,hW,hg⟩ := extend_germ h₁
  exact transport_of_germ h a W hW hg

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
