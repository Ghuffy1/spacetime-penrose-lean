import JSPPenrose.JetOrder
import JSPPenrose.JetIntegrals

/-! Two compact averages equal pointwise have identical action under every compact first jet functional. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {u : E × E → F} {M : Set E}

open scoped Instances
variable [CompleteSpace F] {p : C(K,E)} {S : (E → F) → ℝ} (A : Action p S)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma family_integrable (p : C(K,E)) (hu : ContDiff ℝ ∞ u) (hm : IsCompact M)
    (hz : ∀ x ∉ M, ∀ y, u (x,y) = 0) :
    Integrable (family p (valueJet_smooth hu).continuous) := by
  apply Continuous.integrable_of_hasCompactSupport (ContinuousMap.continuous _)
  apply HasCompactSupport.intro hm
  intro x hx
  exact ContinuousMap.ext (fun t => jet_zero hu (hz x hx) (p t))

lemma family_eval (p : C(K,E)) (hu : ContDiff ℝ ∞ u) (hm : IsCompact M)
    (hz : ∀ x ∉ M, ∀ y, u (x,y) = 0) (t : K) :
    (∫ x, family p (valueJet_smooth hu).continuous x) t =
      (∫ x, u (x,p t), D (fun z => ∫ x, u (x,z)) (p t)) := by
  have hi := family_integrable p hu hm hz
  let L := ContinuousMap.evalCLM ℝ t (M := Fibre E F)
  have hv : Integrable (fun x => valueJet u (x,p t)) := L.integrable_comp hi
  have he := L.integral_comp_comm hi
  refine he.symm.trans ?_
  change (∫ x, valueJet u (x,p t)) = _
  rw [(avg_deriv hu hm hz (p t)).fderiv]
  apply Prod.ext
  · exact ((ContinuousLinearMap.fst ℝ F (E →L[ℝ] F)).integral_comp_comm hv).symm
  · exact ((ContinuousLinearMap.snd ℝ F (E →L[ℝ] F)).integral_comp_comm hv).symm

variable {v : E × E → F} {N : Set E}
include A

theorem Action.swap (hu : ContDiff ℝ ∞ u) (hm : IsCompact M)
    (hz : ∀ x ∉ M, ∀ y, u (x,y) = 0)
    (hv : ContDiff ℝ ∞ v) (hn : IsCompact N) (hw : ∀ x ∉ N, ∀ y, v (x,y) = 0)
    (he : ∀ y, (∫ x, u (x,y)) = ∫ x, v (x,y)) :
    (∫ x, S (fun y => u (x,y))) = ∫ x, S (fun y => v (x,y)) := by
  rw [A.family_eq hu,A.family_eq hv]
  change (∫ x, A.L (family p (valueJet_smooth hu).continuous x)) =
    ∫ x, A.L (family p (valueJet_smooth hv).continuous x)
  rw [A.L.integral_comp_comm (family_integrable p hu hm hz),
    A.L.integral_comp_comm (family_integrable p hv hn hw)]
  apply congrArg A.L
  apply ContinuousMap.ext
  intro t
  rw [family_eval p hu hm hz,family_eval p hv hn hw,he (p t),funext he]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
