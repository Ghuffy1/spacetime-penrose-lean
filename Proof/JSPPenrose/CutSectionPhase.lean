import JSPPenrose.CutSectionLift
import JSPPenrose.AMOuterMinPhase

/-! Transfer of volume supports through the inclusion on both sides of a limiting cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel
variable {S E : Set X}

theorem ae (d : SmoothInitialData X) (e' : AsymptoticEnd P.Outside) {F : X → Prop}
    (h : ∀ᵐ x ∂d.volume, F x) : ∀ᵐ y ∂(P.data d).volume, F y.val := by
  rw [ae_iff] at h ⊢
  let s := {x | ¬ F x}
  let u := toMeasurable d.volume s
  have hu : MeasurableSet u := measurableSet_toMeasurable _ _
  have hv : d.volume u = 0 := (measure_toMeasurable s).trans h
  apply measure_mono_null (t := (Subtype.val : P.Outside → X) ⁻¹' u)
    (fun _ hx => subset_toMeasurable d.volume s hx)
  rw [P.volume e' d (hu.preimage P.me.measurable)]
  exact measure_mono_null (inter_subset_left.trans (image_preimage_subset _ _)) hv

theorem phase_of_pos (e' : AsymptoticEnd P.Outside) (hp : 0 < P.f y.val)
    (ha : MeasurableSet a)
    (hs : ∀ z : P.Outside, 0 < P.f z.val → z.val ∈ S → z ∈ a)
    (h : y.val ∈ phase d S) : y ∈ phase (P.data d) a := by
  intro V hV
  obtain ⟨U,hU,hu⟩ := (mem_nhds_subtype {x | 0 ≤ P.f x} y V).mp hV
  obtain ⟨G,hG,ho,hy⟩ := mem_nhds_iff.mp hU
  have hm := (ho.measurableSet.preimage P.me.measurable).inter ha
  refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_inter
    (show (Subtype.val : P.Outside → X) ⁻¹' G ⊆ V from fun _ hx => hu (hG hx)) Subset.rfl))
  rw [P.volume e' d hm]
  have H := h (G ∩ {x | 0 < P.f x})
    (inter_mem (ho.mem_nhds hy) ((isOpen_lt continuous_const P.smooth.continuous).mem_nhds hp))
  apply H.trans_le
  apply measure_mono
  rintro x ⟨⟨hx,hp⟩,hS⟩
  exact ⟨⟨⟨x,le_of_lt hp⟩,⟨hx,hs ⟨x,le_of_lt hp⟩ hp hS⟩,rfl⟩,hp⟩

theorem surface_of_pos (e' : AsymptoticEnd P.Outside) (hp : 0 < P.f y.val)
    (ha : MeasurableSet a) (he : E =ᵐ[d.volume] P.fill a)
    (h : y.val ∈ surface d E) : y ∈ surface (P.data d) a := by
  have h₁ : y.val ∈ phase d (P.fill a) := (phase_congr d he) ▸ h.1
  have hc : Eᶜ =ᵐ[d.volume] (P.fill a)ᶜ := he.compl
  have h₂ : y.val ∈ phase d (P.fill a)ᶜ := (phase_congr d hc) ▸ h.2
  exact ⟨P.phase_of_pos e' hp ha (fun _ hz => (P.filled a hz).mp) h₁,
    P.phase_of_pos e' hp ha.compl (fun _ hz => (not_congr (P.filled a hz)).mp) h₂⟩

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
