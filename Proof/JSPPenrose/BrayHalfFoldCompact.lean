import JSPPenrose.BrayHalfFoldNull

/-! Compactness through successive cuts. -/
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

local instance BrayHalfFoldCompactMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldCompactBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldCompactDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldCompactDoubleBorel : BorelSpace A.Double := ⟨rfl⟩


theorem preimage_folded (K : Set M) :
    A.folded ⁻¹' K = A.sectionMap false '' (closure U ∩ K) ∪
      A.sectionMap true '' (closure U ∩ K) := by
  have h (s : Bool) (x : A.Double) (hx : x ∈ closure (A.half s)) (hm : x ∈ A.folded ⁻¹' K) :
      x ∈ A.sectionMap s '' (closure U ∩ K) :=
    ⟨A.folded x,⟨A.fold_mem x,hm⟩,A.place_project ((A.half_closure s).subset hx)⟩
  have h' (s : Bool) : A.sectionMap s '' (closure U ∩ K) ⊆ A.folded ⁻¹' K := by
    rintro _ ⟨x,⟨hx,hm⟩,rfl⟩
    change project U (A.place s x) ∈ K
    rwa [A.project_place s hx]
  exact Subset.antisymm
    (fun x hx => (A.both x).imp (fun ha => h _ _ ha hx) (fun ha => h _ _ ha hx))
    (union_subset (h' _) (h' _))

theorem compact_pull (hc : IsCompact (closure U ∩ K)) : IsCompact (A.folded ⁻¹' K) := by
  rw [A.preimage_folded]
  exact (hc.image_of_continuousOn ((A.section_continuous false).mono inter_subset_left)).union
    (hc.image_of_continuousOn ((A.section_continuous true).mono inter_subset_left))

theorem compact_double (hc : IsCompact (closure U)) : CompactSpace A.Double :=
  ⟨by simpa only [preimage_univ] using A.compact_pull (K:=univ) (by rwa [inter_univ])⟩

theorem compact_next (hc : IsCompact (closure U ∩ closure V)) :
    IsCompact (closure (A.folded ⁻¹' V)) := by
  apply (A.compact_pull hc).of_isClosed_subset isClosed_closure
  exact closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage A.folded.continuous)

theorem compact_pair (hc : IsCompact (closure U ∩ (closure V ∩ closure W))) :
    IsCompact (closure (A.folded ⁻¹' V) ∩ closure (A.folded ⁻¹' W)) := by
  apply (A.compact_pull hc).of_isClosed_subset (isClosed_closure.inter isClosed_closure)
  rw [preimage_inter]
  exact inter_subset_inter
    (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage A.folded.continuous))
    (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage A.folded.continuous))

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
