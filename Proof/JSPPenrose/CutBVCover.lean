import JSPPenrose.CutDiagonal
import JSPPenrose.ChartVolumeComparison

/-! On an asymptotic end, almost everywhere convergence on each interior chart suffices globally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}


open BrayHalf.Slice
open scoped Matrix.Norms.Elementwise
local notation "V" => SpatialPoint
variable {c : SmoothCoordinateChart X} {B : Set V} {z : V} {χ : V → ℝ}


lemma ae_chart (D : SmoothInitialData X)
    (hi : c.chart.source ⊆ (𝓡∂ 3).interior X) {P : V → Prop}
    (hP : ∀ᵐ y ∂volume, P y) : ∀ᵐ x ∂D.volume, x ∈ c.chart.source → P (c.chart x) := by
  have h : ∀ᵐ y ∂c.coordinateVolume D, P y := by
    rw [c.coordinateVolume_eq D (fun _ hx => hi hx)]
    exact ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le hP)
  rw [← ae_restrict_iff' c.chart.open_source.measurableSet]
  exact ae_of_ae_map (c.chart.continuousOn.aemeasurable
    c.chart.open_source.measurableSet) h

open TopologicalSpace

lemma from_windows (e : AsymptoticEnd X)
    (h : ∀ x : X, (𝓡∂ 3).IsInteriorPoint x →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Extract d.volume F U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂d.volume, HasLimit F φ x := by
  let : SecondCountableTopology X := e.secondCountableTopology
  let W := {s : Set X // IsOpen s ∧ Extract d.volume F s}
  have : Nonempty W := ⟨⟨∅,isOpen_empty,fun φ _ => ⟨id,strictMono_id,by simp⟩⟩⟩
  let U : W → Set X := fun i => i.val
  have hc : (𝓡∂ 3).interior X ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨V',ho,hm,he⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨V',ho,he⟩,hm⟩
  obtain ⟨w,hw⟩ := (HereditarilyLindelofSpace.isLindelof _).indexed_countable_subcover U
    (fun i => i.property.1) hc
  obtain ⟨φ,hφ,ha⟩ := diagonal (W:=fun n => U (w n)) (fun n => (w n).property.2)
  have hi : ∀ᵐ x ∂d.volume, x ∈ (𝓡∂ 3).interior X := by
    rw [ae_iff]
    simpa only [← Set.mem_compl_iff, (𝓡∂ 3).compl_interior, Set.ofPred_mem_eq] using
      d.volume_boundary e
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hi,ha] with x hx hx'
  exact hx' (hw hx)


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
