import JSPPenrose.BrayHalfLowerTest
import JSPPenrose.RegularLevelSurface

/-! Near a regular level the positive side is connected. A scalar function
touching the frontier of an open set therefore touches one whole side. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

open FixedProfileJet.Exterior EllipticPdes.Sobolev
namespace Jet

variable {y : SpatialPoint} {c : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ}

omit [T2Space M] in
theorem side (hy : y ∈ c.chart.target)
    (hφ : ContDiff ℝ ∞ φ) (hv : grad φ y ≠ 0)
    (hΩ : IsOpen Ω)
    (hs : ∀ᶠ z in 𝓝 y, c.chart.symm z ∈ frontier Ω → φ z ≤ 0) :
    (∀ᶠ z in 𝓝 y, 0 < φ z → c.chart.symm z ∈ Ω) ∨
    (∀ᶠ z in 𝓝 y, 0 < φ z → c.chart.symm z ∉ closure Ω) := by
  have hd : fderiv ℝ φ y ≠ 0 := by
    intro h
    apply hv
    funext i
    unfold grad partialD
    rw [h]
    rfl
  obtain ⟨A,ha,ho,hya⟩ := _root_.mem_nhds_iff.mp ((eventually_mem_set.mpr (c.chart.open_target.mem_nhds hy)).and hs)
  obtain ⟨e,he,ht,hF,-,-⟩ := RegularLevelSurface.exists_euclidean_level_chart
    φ ho hφ.contDiffOn hya hd
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source he))
  let W := ball (e y) r ∩ {p : SurfacePoint × ℝ | 0 < p.2}
  let j := c.chart.symm ∘ e.symm
  have hW : W ⊆ e.target := inter_subset_left.trans hsub
  have hm (z) (hz : z ∈ W) := ha (ht (e.map_target (hW hz)))
  have hj : ContinuousOn j W := c.chart.symm.continuousOn.comp
    (e.symm.continuousOn.mono hW) (fun z hz => (hm z hz).1)
  have hpre : IsPreconnected (j '' W) := by
    have hcv : Convex ℝ W := (convex_ball _ _).inter
      (convex_halfSpace_gt (LinearMap.snd ℝ SurfacePoint ℝ).isLinear 0)
    exact hcv.isPreconnected.image j hj
  have hin : j '' W ⊆ Ω ∪ (closure Ω)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hn : j z ∈ Ω
    · exact Or.inl hn
    right
    intro hh
    have hfr : j z ∈ frontier Ω := ⟨hh,fun hn' => hn (interior_subset hn')⟩
    have hle : φ (e.symm z) ≤ 0 := (hm z hz).2 hfr
    rw [← hF,e.right_inv (hW hz)] at hle
    exact (show 0 < z.2 from hz.2).not_ge hle
  have hnear : ∀ᶠ z in 𝓝 y, 0 < φ z → c.chart.symm z ∈ j '' W := by
    filter_upwards [e.open_source.mem_nhds he,
      (e.continuousAt he).preimage_mem_nhds (ball_mem_nhds _ hr)] with z hz hh hpos
    refine ⟨e z,⟨hh,hpos.trans_eq (hF z).symm⟩,?_⟩
    exact congrArg c.chart.symm (e.left_inv hz)
  have hdj : Disjoint Ω (closure Ω)ᶜ := disjoint_compl_right.mono_left subset_closure
  rcases hpre.subset_or_subset hΩ isClosed_closure.isOpen_compl hdj hin with h|h
  · exact Or.inl (hnear.mono fun _ h' hp => h (h' hp))
  exact Or.inr (hnear.mono fun _ h' hp => h (h' hp))

end Jet

end JSPPenrose.BrayHalf

