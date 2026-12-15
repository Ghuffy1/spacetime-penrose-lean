import JSPPenrose.FirstContactLevels
import JSPPenrose.RegularReduction

/-! Simultaneous continuity from below for the two signs and all compact free searches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField



open TopologicalSpace

theorem support_window_mono (data : SmoothInitialData M) (s : ℝ) (h : V ⊆ H) (t : ℝ) :
    supportRegion data s t V ⊆ supportRegion data s t H := by
  apply closure_mono
  rintro _ ⟨A,ha,hc,hb,hp⟩
  exact ⟨A,ha.trans h,hc,hb,hp⟩

def FreeLevel (data : SmoothInitialData M) (s t : ℝ) : Prop :=
  ∀ H, IsCompact (supportRegion data s t H) → supportRegion data s t H ⊆ interior H →
    supportRegion data s t H ⊆ closure (⋃ b < t, supportRegion data s b H)

variable [SecondCountableTopology M]

theorem free_levels (data : SmoothInitialData M) (s : ℝ) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∉ E, FreeLevel data s t :=
  generic_free_level (fun H t => supportRegion data s t H) (support_window_mono data s)
    fun {_ H t} h => (supportRegion_bound data s t H).subset_region
      (supportRegion_closed _ _ _ _) h

theorem common_level (data : SmoothInitialData M) (hb : 0 < b) :
    ∃ d ∈ Ioo 0 b, ∀ σ : HorizonSign, FreeLevel data σ.factor (-d) := by
  obtain ⟨B,hB,hF⟩ := free_levels data HorizonSign.future.factor
  obtain ⟨W,hW,hP⟩ := free_levels data HorizonSign.past.factor
  obtain ⟨k,hk,hh⟩ := ((hB.union hW).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr (neg_neg_of_pos hb))
  refine ⟨-k,⟨neg_pos.mpr hh.2,by linarith only [hh.1]⟩,?_⟩
  rw [neg_neg]
  rintro (_|_)
  · exact hF _ fun he => hk (Or.inl he)
  exact hP _ fun he => hk (Or.inr he)

end JSPPenrose.FixedProfileJet.ExhaustionData
