import JSPPenrose.AMOuterMinFacing
import JSPPenrose.AMOuterSheetTransfer

/-! Regular coordinate functions, local defining functions and the nullity of a graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Curvature Curvature.Pinning
variable {x : SpatialPoint} {r R s σ : ℝ} {Λ : ℕ → Set M}
    {ρ : ℕ → ℝ} {e : SpatialIndex} {G : Seq} {a₀ : Field}

structure RegularInterface (D : SmoothInitialData M) (E : Set M) (p : M) (f : M → ℝ) : Prop where
  smooth : C∞ f
  zero : f p = 0
  regular : mvfderiv (I:=𝓡∂ 3) f p ≠ 0
  sides : ∀ᶠ z in 𝓝 p, (z ∈ phase D E ↔ f z ≤ 0) ∧ (z ∈ phase D Eᶜ ↔ 0 ≤ f z)
  negligible : ∃ V ∈ 𝓝 p, D.volume (V ∩ surface D E) = 0

theorem graph_null (d : Domain D K c x r) (ha : AffineAlong e a₀)
    (hs : ∀ᶠ y in 𝓝 x, c.chart.symm y ∈ surface D E → a₀ y = 0) :
    ∃ V ∈ 𝓝 (c.chart.symm x), D.volume (V ∩ surface D E) = 0 := by
  obtain ⟨b,hb,hh⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds x d.pos) hs)
  have ht : closedBall x b ⊆ c.chart.target := fun _ hz => d.chart (hh hz).1
  let V := closedBall x b ∩ c.chart.symm ⁻¹' surface D E
  have hV : IsClosed V := (c.chart.continuousOn_symm.mono ht).preimage_isClosed_of_isClosed
    isClosed_closedBall (surface_closed D E)
  have hn : volume V = 0 := by
    by_contra! h
    obtain ⟨u,hu,hw⟩ := width hV.measurableSet (pos_iff_ne_zero.mpr h)
    obtain ⟨z,hz,hz'⟩ := hw e
    have h₁ : a₀ z = 0 := (hh hz.1).2 hz.2
    have h₂ : a₀ (z + u • spatialDirection e) = 0 := (hh hz'.1).2 hz'.2
    rw [ha,h₁,zero_add] at h₂
    exact hu.ne' h₂
  have hv := chart_null D hV.measurableSet (inter_subset_left.trans ht)
    (fun z hz => d.inside (interior_subset (d.core z (hh hz.1).1))) hn
  refine ⟨c.chart.symm '' closedBall x b,
    c.chart.symm.image_mem_nhds d.center (closedBall_mem_nhds x hb),measure_mono_null ?_ hv⟩
  rintro _ ⟨⟨z,hz,rfl⟩,hh⟩
  exact ⟨z,⟨hz,hh⟩,rfl⟩

theorem coordinate_normal [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hx : x ∈ c.chart.target) (h : Germ a₀ x) (he : pd e a₀ x = 1) (hσ : |σ| = 1) :
    ∃ f : M → ℝ, C∞ f ∧ mvfderiv (I:=𝓡∂ 3) f (c.chart.symm x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (c.chart.symm x), f z = σ * a₀ (c.chart z) := by
  let w := fun z => σ * a₀ z
  have hw : Germ w x := (germ_const _ _).mul h
  have ht := c.chart.map_target hx
  have hc : Tendsto c.chart (𝓝 (c.chart.symm x)) (𝓝 x) := by
    simpa only [c.chart.right_inv hx] using (c.chart.continuousAt ht).tendsto
  have hg : ∀ᶠ z in 𝓝 (c.chart.symm x),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (w ∘ c.chart) z := by
    filter_upwards [c.chart.open_source.mem_nhds ht,hc.eventually hw] with y hy hh
    exact hh.contMDiffAt.comp y (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hy))
  obtain ⟨f,hf,hf'⟩ := germ_extend hg
  have hv : Exterior.grad w x ≠ 0 := by
    intro hh
    have h0 : pd e w x = 0 := congrFun hh e
    unfold w at h0
    rw [pd_mul (germ_const _ _) h,pd_const,zero_mul,zero_add,he,mul_one] at h0
    rw [h0,abs_zero] at hσ
    exact zero_ne_one hσ
  obtain ⟨_,hreg,_⟩ := intrinsic_chart_leaf D 0 hx (hw.smooth.of_le (by simp)) hv
  exact ⟨f,hf,(show mvfderiv (I:=𝓡∂ 3) f (c.chart.symm x) =
    mvfderiv (I:=𝓡∂ 3) (w ∘ c.chart) (c.chart.symm x) from hf'.mfderiv_eq).trans_ne hreg,hf'⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
