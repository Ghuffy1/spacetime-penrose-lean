import JSPPenrose.AMOuterMinDomain
import Mathlib.MeasureTheory.Measure.Support

/-! Support of a binary phase, its complement and the common interface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

theorem phase_support (D : SmoothInitialData M) (E : Set M) :
    phase D E = (D.volume.restrict E).support := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h U hU
    obtain ⟨V,hVU,ho,hx⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.restrict_apply ho.measurableSet]
    exact h V (ho.mem_nhds hx)
  · intro h U hU
    obtain ⟨V,hVU,ho,hx⟩ := mem_nhds_iff.mp hU
    have hv := h V (ho.mem_nhds hx)
    rw [Measure.restrict_apply ho.measurableSet] at hv
    exact hv.trans_le (measure_mono (inter_subset_inter hVU Subset.rfl))

theorem phase_closed (D : SmoothInitialData M) (E : Set M) : IsClosed (phase D E) := by
  rw [phase_support]
  exact Measure.isClosed_support

theorem surface_closed (D : SmoothInitialData M) (E : Set M) : IsClosed (surface D E) :=
  (phase_closed D E).inter (phase_closed D Eᶜ)

theorem phase_union (D : SmoothInitialData M) (hE : MeasurableSet E) :
    phase D E ∪ phase D Eᶜ = univ := by
  letI : Measure.IsOpenPosMeasure D.volume := D.volume_isOpenPosMeasure
  rw [phase_support,phase_support,← Measure.support_add,
    Measure.restrict_add_restrict_compl hE,Measure.support_eq_univ]

theorem phase_or (D : SmoothInitialData M) (hE : MeasurableSet E) (p : M) :
    p ∈ phase D E ∨ p ∈ phase D Eᶜ :=
  show p ∈ phase D E ∪ phase D Eᶜ by rw [phase_union D hE]; trivial

theorem phase_mono (D : SmoothInitialData M) (h : E ⊆ S) : phase D E ⊆ phase D S :=
  fun _ hx U hU => (hx U hU).trans_le (measure_mono (inter_subset_inter Subset.rfl h))

theorem phase_congr (D : SmoothInitialData M) (h : E =ᵐ[D.volume] S) :
    phase D E = phase D S := by
  rw [phase_support,phase_support,Measure.restrict_congr_set h]

variable [SigmaCompactSpace M]

theorem ae_phase (D : SmoothInitialData M) (hE : MeasurableSet E) :
    ∀ᵐ x ∂D.volume, x ∈ E → x ∈ phase D E := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  rw [phase_support,← ae_restrict_iff' hE]
  exact Measure.support_mem_ae

theorem ae_binary (D : SmoothInitialData M) (hE : MeasurableSet E) :
    ∀ᵐ x ∂D.volume, (x ∈ E → x ∈ phase D E) ∧ (x ∉ E → x ∈ phase D Eᶜ) :=
  (ae_phase D hE).and (ae_phase D hE.compl)

theorem phase_ae_of_open (D : SmoothInitialData M) (hE : MeasurableSet E)
    (ho : IsOpen S) : S ⊆ (phase D E)ᶜ ↔ ∀ᵐ x ∂D.volume.restrict S, x ∉ E := by
  constructor
  · intro h
    filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae (ae_phase D hE)]
      with x hx he using mt he (h hx)
  · intro h p hp
    intro he
    have ha := he S (ho.mem_nhds hp)
    have hx : D.volume.restrict S E = 0 := by simp only [ae_iff,not_not] at h; exact h
    rw [Measure.restrict_apply hE,inter_comm] at hx
    exact ha.ne' hx

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
