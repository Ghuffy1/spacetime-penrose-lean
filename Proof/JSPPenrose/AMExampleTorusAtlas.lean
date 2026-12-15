import JSPPenrose.AMExampleTorus

/-! An atlas of local lifts, modeled on the open half-space through the exponential chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Torus

def patch (p : Space) : OpenPartialHomeomorph Space Solid.Plane :=
  (lift p).trans Solid.plane.symm.toHomeomorph.toOpenPartialHomeomorph

lemma patch_mem (p : Space) : p ∈ (patch p).source := ⟨center p, trivial⟩

lemma patch_smooth (p q : Space) :
    ContMDiffOn I₃ I₃ ∞ ((patch p).symm.trans (patch q))
      ((patch p).symm.trans (patch q)).source := by
  intro y hy
  have hy' : proj (Solid.plane y) ∈ (lift q).source := by
    have h : (lift p).symm (Solid.plane y) ∈ (lift q).source := hy.2.1
    rwa [inverse] at h
  obtain ⟨a,ha⟩ := translate hy'
  have hr : ContDiffAt ℝ ∞ (lift q ∘ proj) (Solid.plane y) :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq ha
  apply ContMDiffAt.contMDiffWithinAt
  change ContMDiffAt I₃ I₃ ∞ (fun z => Solid.plane.symm (lift q ((lift p).symm (Solid.plane z)))) y
  rw [inverse]
  exact (Solid.plane.symm.contMDiff _).comp y (hr.contMDiffAt.comp y (Solid.plane.contMDiff y))

def block (p : Space) (z : Solid.Plane) := (patch p).trans (chartAt H₃ z)

instance charts : ChartedSpace H₃ Space where
  atlas := {e | ∃ p z, e = block p z}
  chartAt p := block p (patch p p)
  mem_chart_source p := ⟨patch_mem p,mem_chart_source H₃ (patch p p)⟩
  chart_mem_atlas _ := ⟨_,_,rfl⟩

theorem change (s t : Space) (p q : Solid.Plane) :
    ContMDiffOn I₃ I₃ ∞ ((block s p).symm.trans (block t q))
      ((block s p).symm.trans (block t q)).source := by
  let g := (patch s).symm.trans (patch t)
  let D := ((block s p).symm.trans (block t q)).source
  have hc : ContMDiffOn I₃ I₃ ∞ (chartAt H₃ p).symm D :=
    contMDiffOn_chart_symm.mono (fun _ hx => hx.1.1)
  have hg : MapsTo (chartAt H₃ p).symm D g.source := fun _ hx => ⟨hx.1.2,hx.2.1⟩
  have hh : MapsTo (g ∘ (chartAt H₃ p).symm) D (chartAt H₃ q).source := fun _ hx => hx.2.2
  exact contMDiffOn_chart.comp ((patch_smooth s t).comp hc hg) hh

instance manifold : IsManifold I₃ ∞ Space := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨s,p,rfl⟩ ⟨t,q,rfl⟩
  rw [← contMDiffOn_iff_contDiffOn]
  exact (𝓡∂ 3).contMDiff.comp_contMDiffOn
    ((change s t p q).comp ((𝓡∂ 3).contMDiffOn_symm.mono inter_subset_right) (fun _ hx => hx.1))

theorem patch_forward (s : Space) :
    ContMDiffOn I₃ I₃ ∞ (patch s) (patch s).source := by
  intro z hz
  let p := patch s z
  let c := chartAt H₃ p
  have hp : p ∈ c.source := mem_chart_source _ _
  have he : block s p ∈ atlas H₃ Space := ⟨s,p,rfl⟩
  have hf : ContMDiffAt I₃ I₃ ∞ (block s p) z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) ⟨hz,hp⟩
  have hi : ContMDiffAt I₃ I₃ ∞ c.symm (block s p z) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (c.map_source hp)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hi.comp z hf).congr_of_eventuallyEq
  filter_upwards [(patch s).continuousAt hz |>.eventually (c.open_source.eventually_mem hp)]
    with y hy
  exact (c.left_inv hy).symm

theorem patch_backward (s : Space) :
    ContMDiffOn I₃ I₃ ∞ (patch s).symm (patch s).target := by
  intro p hp
  let c := chartAt H₃ p
  have hc : p ∈ c.source := mem_chart_source _ _
  have he : block s p ∈ atlas H₃ Space := ⟨s,p,rfl⟩
  have hf : ContMDiffAt I₃ I₃ ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hc
  have hx : c p ∈ (block s p).target :=
    ⟨c.map_source hc,show c.symm (c p) ∈ (patch s).target by rw [c.left_inv hc]; exact hp⟩
  have hi : ContMDiffAt I₃ I₃ ∞ (block s p).symm (c p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (hi.comp p hf).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hc] with y hy
  exact congrArg (patch s).symm (c.left_inv hy).symm


theorem lift_smooth (p : Space) : ContMDiffOn I₃ Iₑ ∞ (lift p) (lift p).source := by
  have h := Solid.plane.contMDiff.comp_contMDiffOn (patch_forward p)
  have he : Solid.plane ∘ patch p = lift p := by
    funext x
    exact Solid.plane.apply_symm_apply _
  rw [he] at h
  exact h.mono (fun _ hx => ⟨hx,trivial⟩)

theorem reverse_smooth (p : Space) : ContMDiffOn Iₑ I₃ ∞ (lift p).symm (lift p).target := by
  have hm : MapsTo Solid.plane.symm (lift p).target (patch p).target := by
    intro y hy
    exact ⟨trivial,show Solid.plane (Solid.plane.symm y) ∈ (lift p).target by
      rwa [Solid.plane.apply_symm_apply]⟩
  have h := (patch_backward p).comp Solid.plane.symm.contMDiff.contMDiffOn hm
  have he : (patch p).symm ∘ Solid.plane.symm = (lift p).symm := by
    funext x
    exact congrArg (lift p).symm (Solid.plane.apply_symm_apply x)
  rwa [he] at h

end Torus

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
