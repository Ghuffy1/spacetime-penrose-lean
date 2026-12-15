import JSPPenrose.BrayHalfFoldSplit

/-! Select a half carrying a nontrivial test of nonpositive energy. -/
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

local instance BrayHalfFoldDescentMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldDescentBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldDescentDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldDescentDoubleBorel : BorelSpace A.Double := ⟨rfl⟩


variable [T2Space M]

def NonpositiveOn (data : SmoothInitialData M) (W : Set M) : Prop :=
  ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f ∧ (∃ x ∈ W, f x ≠ 0) ∧
    IntegrableOn (Capacity.density data f) W data.volume ∧
    (∫ x in W, Capacity.density data f x ∂data.volume) ≤ 0

theorem zero_on (data : SmoothInitialData M) (ho : IsOpen W) (hz : ∀ x ∈ W, f x = 0) :
    (∫ x in W, Capacity.density data f x ∂data.volume) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  apply density_zero
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [ho.mem_nhds hx] with y hy
  exact hz y hy

variable [SigmaCompactSpace M]

theorem descend (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hn : data.volume (frontier U) = 0)
    (ho : IsOpen W) (h : NonpositiveOn A.doubled (A.folded ⁻¹' W)) :
    NonpositiveOn data (U ∩ W) := by
  obtain ⟨u,hu,⟨z,hz,hz'⟩,hi',he⟩ := h
  by_contra ht
  let e (s : Bool) := ∫ x in A.slice s W, Capacity.density A.doubled u x ∂A.doubled.volume
  have hp (s : Bool) (hh : ∃ x ∈ A.slice s W, u x ≠ 0) : 0 < e s := by
    by_contra! hle
    obtain ⟨f,hf⟩ := A.restrict_smooth s hu
    obtain ⟨h₁,h₂⟩ := A.restriction_energy hi ho hu hf
    obtain ⟨x,hx,hx'⟩ := hh
    refine ht ⟨f,hf.1,⟨A.folded x,⟨A.half_fold hx.1,hx.2⟩,?_⟩,
      h₁.mp (hi'.mono_set inter_subset_right),h₂.ge.trans hle⟩
    rw [A.restriction_eq hf (subset_closure hx.1)]
    exact hx'
  have ha (s : Bool) : 0 ≤ e s := by
    by_cases hs : ∃ x ∈ A.slice s W, u x ≠ 0
    · exact (hp s hs).le
    push Not at hs
    exact (zero_on A.doubled (A.slice_open s ho) hs).ge
  rw [A.split_integral hi hn ho hi'] at he
  change e false + e true ≤ 0 at he
  obtain ⟨s,hs⟩ := A.slice_nonzero ho hu.continuous hz hz'
  cases s
  · linarith only [hp false hs,ha true,he]
  linarith only [hp true hs,ha false,he]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
