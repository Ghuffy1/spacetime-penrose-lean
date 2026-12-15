import JSPPenrose.BrayHalfFoldNull

/-! The open halves split the energy of a smooth test over any lifted domain. -/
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

local instance BrayHalfFoldSplitMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldSplitBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldSplitDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldSplitDoubleBorel : BorelSpace A.Double := ⟨rfl⟩


theorem slice_disjoint (W : Set M) : Disjoint (A.slice false W) (A.slice true W) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (show x ∈ (closure (A.half false))ᶜ from (A.half_other false).symm.subset hy.1)
    (subset_closure hx.1)

theorem slice_nonzero (ho : IsOpen W) (hu : Continuous u)
    (hz : z ∈ A.folded ⁻¹' W) (hne : u z ≠ 0) :
    ∃ s, ∃ x ∈ A.slice s W, u x ≠ 0 := by
  have h : {x | u x ≠ 0} ∩ (A.folded ⁻¹' W) ∈ 𝓝 z :=
    inter_mem ((isOpen_ne_fun hu continuous_const).mem_nhds hne)
      ((ho.preimage A.folded.continuous).mem_nhds hz)
  obtain ⟨s,hs⟩ : ∃ s, z ∈ closure (A.half s) := by
    rcases A.both z with h | h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff_nhds.mp hs _ h
  exact ⟨s,x,⟨hx',hx.2⟩,hx.1⟩

variable [T2Space M] [SigmaCompactSpace M]

theorem slices_ae (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hn : data.volume (frontier U) = 0) (W : Set M) :
    A.folded ⁻¹' W =ᵐ[A.doubled.volume] A.slice false W ∪ A.slice true W := by
  have hh : ∀ᵐ z ∂A.doubled.volume, z ∉ frontier (A.half false) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using A.seam_null hi hn false
  filter_upwards [hh] with x hx
  constructor
  · intro h
    by_cases hm : x ∈ A.half false
    · exact Or.inl ⟨hm,h⟩
    exact Or.inr ⟨(A.half_other false).subset (fun hc => hx ⟨hc,fun h => hm (interior_subset h)⟩),h⟩
  exact fun h => h.elim (fun hs => hs.2) (fun hs => hs.2)

theorem split_integral (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hn : data.volume (frontier U) = 0) (ho : IsOpen W)
    (hu : IntegrableOn u (A.folded ⁻¹' W) A.doubled.volume) :
    (∫ x in A.folded ⁻¹' W, u x ∂A.doubled.volume) =
      (∫ x in A.slice false W, u x ∂A.doubled.volume) +
      ∫ x in A.slice true W, u x ∂A.doubled.volume := by
  rw [Measure.restrict_congr_set (A.slices_ae hi hn W)]
  exact setIntegral_union (A.slice_disjoint W) (A.slice_open true ho).measurableSet
    (hu.mono_set inter_subset_right) (hu.mono_set inter_subset_right)

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
