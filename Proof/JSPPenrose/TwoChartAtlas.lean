import JSPPenrose.SheetDouble

/-! A smooth atlas from two mutually compatible open identifications with a given manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal



variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

variable {Z : Type*} [TopologicalSpace Z]
local notation "H₃" => EuclideanHalfSpace 3
local notation "I₃" => (𝓡∂ 3)

structure TwoChartCover (M Z : Type*) [TopologicalSpace M] [ChartedSpace H₃ M]
    [TopologicalSpace Z] where
  map : Bool → OpenPartialHomeomorph Z M
  cover : ∀ z : Z, ∃ s, z ∈ (map s).source
  smooth : ∀ s t, ContMDiffOn I₃ I₃ ∞ ((map s).symm.trans (map t))
    ((map s).symm.trans (map t)).source

namespace TwoChartCover
variable (A : TwoChartCover M Z)
def block (s : Bool) (p : M) := (A.map s).trans (chartAt H₃ p)

@[instance_reducible]
def charts : ChartedSpace H₃ Z where
  atlas := {e | ∃ s p, e = A.block s p}
  chartAt z := A.block (A.cover z).choose (A.map (A.cover z).choose z)
  mem_chart_source z := ⟨(A.cover z).choose_spec,mem_chart_source _ _⟩
  chart_mem_atlas _ := ⟨_,_,rfl⟩

theorem change (s t : Bool) (p q : M) :
    ContMDiffOn I₃ I₃ ∞ ((A.block s p).symm.trans (A.block t q))
      ((A.block s p).symm.trans (A.block t q)).source := by
  let g := (A.map s).symm.trans (A.map t)
  let D := ((A.block s p).symm.trans (A.block t q)).source
  have hc : ContMDiffOn I₃ I₃ ∞ (chartAt H₃ p).symm D :=
    contMDiffOn_chart_symm.mono (fun _ hx => hx.1.1)
  have hg : MapsTo (chartAt H₃ p).symm D g.source := fun _ hx => ⟨hx.1.2,hx.2.1⟩
  have hh : MapsTo (g ∘ (chartAt H₃ p).symm) D (chartAt H₃ q).source := fun _ hx => hx.2.2
  exact contMDiffOn_chart.comp ((A.smooth s t).comp hc hg) hh

theorem manifold : letI := A.charts; IsManifold I₃ ∞ Z := by
  let := A.charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨s,p,rfl⟩ ⟨t,q,rfl⟩
  rw [← contMDiffOn_iff_contDiffOn]
  exact (𝓡∂ 3).contMDiff.comp_contMDiffOn
    ((A.change s t p q).comp ((𝓡∂ 3).contMDiffOn_symm.mono inter_subset_right) (fun _ hx => hx.1))

end TwoChartCover

end JSPPenrose.FixedProfileJet.ExhaustionData
