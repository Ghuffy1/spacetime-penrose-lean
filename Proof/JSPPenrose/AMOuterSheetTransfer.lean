import JSPPenrose.AMOuterSupportPatch
import JSPPenrose.AMOuterSheet
import JSPPenrose.AMOuterPlane

/-! Turning a regular coordinate germ into a global smooth sheet test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open JSPPenrose.AMOuter.Curvature.Sheets
variable {H : Set M} {S : Set SpatialPoint} {z : SpatialPoint}
open TopologicalSpace JSPPenrose.AMOuter.Curvature
variable [T2Space M] [SigmaCompactSpace M]

theorem germ_extend {f : M → ℝ}
    (h : ∀ᶠ z in 𝓝 p, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f z) :
    ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧ g =ᶠ[𝓝 p] f := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp h
  have hd : Disjoint Vᶜ ({p} : Set M) := by simpa using hp
  obtain ⟨ρ,hz,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    ho.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  refine ⟨fun z => ρ z * f z,fun z => ?_,?_⟩
  · by_cases hs : z ∈ V
    · exact (ρ.property z).mul (hV hs)
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) z from
      contMDiffAt_const).congr_of_eventuallyEq
    filter_upwards [hz.filter_mono (nhds_le_nhdsSet hs)] with x hx
    simp only [hx,zero_mul]
  filter_upwards [hone.filter_mono (nhds_le_nhdsSet (mem_singleton p))] with x hx
  simp only [hx,one_mul]

theorem patch_sheet (data : SmoothInitialData M) (hx : x ∈ c.chart.target)
    (hd : IsClosed D) (hw : Germ w x) (hr : fderiv ℝ w x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ frontier (patch c D) → w y = 0) :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f ∧
      mvfderiv (I:=𝓡∂ 3) f (c.chart.symm x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (c.chart.symm x), z ∈ frontier D → f z = 0 := by
  have ht := c.chart.map_target hx
  have hc : Tendsto c.chart (𝓝 (c.chart.symm x)) (𝓝 x) := by
    simpa only [c.chart.right_inv hx] using (c.chart.continuousAt ht).tendsto
  have hg : ∀ᶠ z in 𝓝 (c.chart.symm x),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (w ∘ c.chart) z := by
    filter_upwards [c.chart.open_source.mem_nhds ht,hc.eventually hw] with y hy hh
    exact hh.contMDiffAt.comp y (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hy))
  obtain ⟨f,hf,he⟩ := germ_extend hg
  have hv : Exterior.grad w x ≠ 0 := by
    intro h
    apply hr
    ext v
    rw [fderiv_apply]
    have h0 (i : SpatialIndex) : pd i w x = 0 := congrFun h i
    simp [h0]
  obtain ⟨_,hreg,_⟩ := intrinsic_chart_leaf data 0 hx (hw.smooth.of_le (by simp)) hv
  refine ⟨f,hf,(show mvfderiv (I:=𝓡∂ 3) f (c.chart.symm x) =
    mvfderiv (I:=𝓡∂ 3) (w ∘ c.chart) (c.chart.symm x) from he.mfderiv_eq).trans_ne hreg,?_⟩
  filter_upwards [he,c.chart.open_source.mem_nhds ht,hc.eventually hs] with y hey hy hh h
  rw [hey]
  apply hh
  rwa [patch_frontier (c.chart.map_source hy) hd,c.chart.left_inv hy]

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
