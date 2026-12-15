import JSPPenrose.BrayHalfFoldMirror
import JSPPenrose.BrayHalfFoldWinding
import JSPPenrose.BrayHalfFoldTriple
import JSPPenrose.BrayHalfNonpositive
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

local instance BrayHalfFoldCrossingMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldCrossingBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldCrossingDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldCrossingDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open JSPPenrose.BrayHalf.Rectangle
variable {F : Potential M} {δ γ : Plane → M} {x y : Plane} {n m : ℤ}


variable {A} [T2Space M] [CompactSpace A.Double]

theorem crossing (ha : F.Respects A false) (hw : F.Winding γ)
    (hs : ∀ p, γ p ∈ closure U)
    (hK : A.Face K f) (hL : A.Face L g) (hd : Disjoint K L)
    (h₀ : ∀ x : ℝ, γ (x,0) ∈ K) (h₁ : ∀ x : ℝ, γ (x,1) ∈ L) :
    NonpositiveOn A.doubled Set.univ := by
  obtain ⟨θ,hθ⟩ := (hw.section ha (fun p => A.contains (hs p))).angular
  obtain ⟨u,hu⟩ := hK.mirror
  obtain ⟨v,hv⟩ := hL.mirror
  have eh (p : Plane) : A.folded (((A.port false).symm ∘ γ) p) = γ p :=
    A.section_fold false (hs p)
  have hh : Disjoint (A.folded ⁻¹' K) (A.folded ⁻¹' L) :=
    Set.disjoint_left.mpr fun _ hk hl => Set.disjoint_left.mp hd hk hl
  obtain ⟨w,hw',hn,he⟩ := Spectrum.nonpositive hθ A.all_inside hu hv hh
    (fun x => by rw [mem_preimage,eh]; exact h₀ x)
    (fun x => by rw [mem_preimage,eh]; exact h₁ x)
  refine ⟨w,hw',?_,A.doubled.continuous_integrableOn_compact (density_continuous _ hw')
    isCompact_univ,?_⟩
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    exact ⟨x,mem_univ x,hx⟩
  rw [setIntegral_univ]
  exact he

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
