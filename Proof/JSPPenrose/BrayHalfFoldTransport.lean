import JSPPenrose.BrayHalfPatchEnergy

/-! Smooth restriction and conformal energy on the open halves. -/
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

local instance BrayHalfFoldTransportMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldTransportBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldTransportDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldTransportDoubleBorel : BorelSpace A.Double := ⟨rfl⟩


def slice (s : Bool) (W : Set M) := A.half s ∩ A.folded ⁻¹' W

theorem slice_open (s : Bool) (ho : IsOpen W) : IsOpen (A.slice s W) :=
  (A.half_open s).inter (ho.preimage A.folded.continuous)

theorem section_fold (s : Bool) (hp : p ∈ closure U) :
    A.folded ((A.port s).symm p) = p := by
  rw [← A.half_port (A.close_section s hp),(A.port s).right_inv (A.contains hp)]

theorem same_section (s t : Bool) (hp : p ∈ frontier U) :
    (A.port s).symm p = (A.port t).symm p := by
  change A.inject s p = A.inject t p
  rw [A.inject_positive s hp.1,A.inject_positive t hp.1,A.place_same s t hp]

theorem slice_match (s : Bool) (ho : IsOpen W) :
    Match (A.patch s) (A.slice s W) (U ∩ W) := by
  refine ⟨fun _ hx => A.half_source (subset_closure hx.1),fun _ hx => A.contains (subset_closure hx.1),
    fun z hz => ?_,fun x hx => ?_,(A.slice_open s ho).measurableSet,
    (A.open_side.inter ho).measurableSet⟩
  · change A.port s z ∈ U ∩ W
    rw [A.half_port (subset_closure hz.1)]
    exact ⟨A.half_fold hz.1,hz.2⟩
  refine ⟨A.section_side s hx.1,?_⟩
  change A.folded ((A.port s).symm x) ∈ W
  rw [A.section_fold s (subset_closure hx.1)]
  exact hx.2

def Restriction (s : Bool) (u : A.Double → ℝ) (f : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f ∧ ∀ x ∈ closure U, f =ᶠ[𝓝 x] u ∘ (A.port s).symm

theorem restrict_smooth [T2Space M] [SigmaCompactSpace M] (s : Bool)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) : ∃ f, A.Restriction s u f :=
  extend_near isClosed_closure (A.port s).open_target A.contains
    (hu.comp_contMDiffOn (A.port_back s))

theorem restriction_eq (h : A.Restriction s u f) (hz : z ∈ closure (A.half s)) :
    f (A.folded z) = u z := by
  rw [(h.2 _ (A.fold_mem z)).eq_of_nhds,comp_apply,← A.half_port hz,
    (A.port s).left_inv (A.half_source hz)]

theorem restriction_match (hf : A.Restriction s u f) (hg : A.Restriction t u g)
    (hp : p ∈ frontier U) : f p = g p := by
  rw [(hf.2 _ hp.1).eq_of_nhds,(hg.2 _ hp.1).eq_of_nhds,comp_apply,comp_apply,A.same_section s t hp]

theorem restriction_energy [T2Space M] [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen W)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) (hf : A.Restriction s u f) :
    (IntegrableOn (Capacity.density A.doubled u) (A.slice s W) A.doubled.volume ↔
      IntegrableOn (Capacity.density data f) (U ∩ W) data.volume) ∧
    (∫ z in A.slice s W, Capacity.density A.doubled u z ∂A.doubled.volume) =
      ∫ x in U ∩ W, Capacity.density data f x ∂data.volume := by
  have h := (A.slice_match s ho).energy A.all_inside hi hu hf.1 (fun x hx => hf.2 x (subset_closure hx.1))
  cases s <;> exact h

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
