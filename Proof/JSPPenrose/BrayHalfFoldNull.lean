import JSPPenrose.BrayHalfFoldTransport

/-! Null sets pull back under the fold. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfFoldNullMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldNullBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldNullDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldNullDoubleBorel : BorelSpace A.Double := ⟨rfl⟩


theorem closed_match (s : Bool) :
    Match (A.patch s) (closure (A.half s)) (closure U) := by
  refine ⟨fun _ hx => A.half_source hx,A.contains,fun z hz => ?_,fun x hx =>
    A.close_section s hx,isClosed_closure.measurableSet,isClosed_closure.measurableSet⟩
  change A.port s z ∈ closure U
  rw [A.half_port hz]
  exact A.fold_mem z

theorem both (z : A.Double) : z ∈ closure (A.half false) ∨ z ∈ closure (A.half true) := by
  by_cases h : z ∈ closure (A.half false)
  · exact Or.inl h
  exact Or.inr (subset_closure ((A.half_other false).subset h))

variable [T2Space M] [SigmaCompactSpace M]

theorem closed_volume (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (s : Bool) (hk : MeasurableSet K) :
    A.doubled.volume (A.folded ⁻¹' K ∩ closure (A.half s)) = data.volume (K ∩ closure U) := by
  have hm := A.closed_match s
  have he := congrArg (fun μ : Measure M => μ K) (hm.volume A.all_inside hi)
  rw [Measure.map_apply_of_aemeasurable hm.aemeasurable hk,
    Measure.restrict_apply' isClosed_closure.measurableSet,Measure.restrict_apply hk] at he
  have heq : A.folded ⁻¹' K ∩ closure (A.half s) =
      (A.patch s).map ⁻¹' K ∩ closure (A.half s) := by
    ext z
    rw [mem_inter_iff,mem_inter_iff]
    refine and_congr_left_iff.mpr fun hz => ?_
    change A.folded z ∈ K ↔ A.port s z ∈ K
    rw [A.half_port hz]
  rw [heq,he]
  cases s <;> rfl

theorem fold_null (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hk : MeasurableSet K) (hn : data.volume K = 0) :
    A.doubled.volume (A.folded ⁻¹' K) = 0 := by
  have h (s : Bool) : A.doubled.volume (A.folded ⁻¹' K ∩ closure (A.half s)) = 0 := by
    rw [A.closed_volume hi s hk]
    exact measure_mono_null inter_subset_left hn
  apply measure_mono_null _ (measure_union_null (h false) (h true))
  intro z hz
  exact (A.both z).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)

theorem fold_frontier_null (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hn : data.volume (frontier V) = 0) :
    A.doubled.volume (frontier (A.folded ⁻¹' V)) = 0 :=
  measure_mono_null (A.folded.continuous.frontier_preimage_subset V)
    (A.fold_null hi isClosed_frontier.measurableSet hn)

theorem seam_null (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hn : data.volume (frontier U) = 0) (s : Bool) :
    A.doubled.volume (frontier (A.half s)) = 0 := by
  apply measure_mono_null _ (A.fold_null hi isClosed_frontier.measurableSet hn)
  intro z hz
  change A.folded z ∈ frontier U
  rw [← A.half_port hz.1]
  exact A.port_fixed hz

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
