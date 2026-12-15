import JSPPenrose.TimeExpansionChart
import JSPPenrose.FaceProfileOutward
import JSPPenrose.CommonCollarFiniteCover

/-! A single scale threshold works on the full closed strip for any smoothing window with positive left endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open NormalCollarData

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S]
  {a b r : ℝ} [Fact (a < b)]
attribute [local instance] faceStripAtlas faceStripSmooth
variable (F H : SmoothInitialData (S × Icc a b)) {V : Set ℝ}

attribute [local irreducible] signedLevel

theorem time_expansion_strip (s : ℝ) (ha : a < 0) (hr : 0 < r) (hb : r < b)
    (he : ∀ z : S, ∀ y ∈ (ProductCollar.interiorChart (left := a) (right := b) z).chart.target,
      y 0 = 0 →
      let c := ProductCollar.interiorChart z
      c.metricInCoordinates H y = c.metricInCoordinates F y ∧
      (∀ i, c.metricInCoordinates F y 0 i = if i = 0 then 1 else 0) ∧
      c.tensorComponents F.traceReversedData.secondFundamentalForm y 0 0 =
        c.tensorComponents H.traceReversedData.secondFundamentalForm y 0 0)
    (hV : IsOpen V) (hv : Convex ℝ V)
    (hF : ∀ p : S × Icc a b, compactTime p ∈ Icc (0:ℝ) r → signedLevel F s compactTime p ∈ V)
    (hH : ∀ p : S × Icc a b, compactTime p = 0 → signedLevel H s compactTime p ∈ V)
    {d₀ d₁ : ℝ} (h₀ : 0 < d₀) (h₁ : d₀ < d₁) :
    ∃ L > (0:ℝ), ∀ l u scale : ℝ, l < u → u < 1 → L ≤ scale →
      ∀ p : S × Icc a b, compactTime p ∈ Icc (0:ℝ) r →
        signedLevel (F.fullExactSmoothedData H compactTime compactTime_smooth d₀ d₁ l u scale)
          s compactTime p ∈ V := by
  classical
  obtain ⟨centers,hcenters,radii,_,htarget,hcoverage⟩ :=
    exists_finite_common_collar_charts (S := S) 0 r le_rfl hr (by rwa [neg_zero]) hb
  let index := {z : S // z ∈ centers}
  let C : index → SmoothCoordinateChart (S × Icc a b) := fun i => ProductCollar.interiorChart i.val
  let core : index → Set SpatialPoint := fun i =>
    (fun x : ℝ × SurfacePoint => leafInclusion x.1 x.2) ''
      (Icc (0:ℝ) r ×ˢ closedBall (chartAt SurfacePoint i.val i.val) (radii i.val))
  have hc (i) : IsCompact (core i) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image gaussianUncurryLeafInclusion_contDiff.continuous
  have hm (i) : core i ⊆ (C i).chart.target := by
    simpa only [neg_zero] using htarget i.val i.property
  have ht (i) (y : SpatialPoint) (hy : y ∈ (C i).chart.target) :
      compactTime ((C i).chart.symm y) = y 0 := by
    rw [ProductCollar.interiorChart_target] at hy
    exact compact_coordinate_time i.val y hy.2.1 hy.2.2
  have hy (i) (y : SpatialPoint) (h : y ∈ core i) : y 0 ∈ Icc (0:ℝ) r := by
    obtain ⟨⟨t,z⟩,hx,rfl⟩ := h
    rw [leafInclusion_zero]
    exact hx.1
  have hall (i : index) := time_expansion_chart F H (C i) s compactTime_smooth (ht i)
    (hc i) (hm i) (fun y h => (hy i y h).1)
    (fun _ h => (he i.val _ h (leafInclusion_zero _ _)).1)
    (fun _ h => (he i.val _ h (leafInclusion_zero _ _)).2.1)
    (fun _ h hzero => (he i.val _ (hm i h) hzero).2.2)
    hV hv (fun y h => hF _ (by rw [ht i _ (hm i h)]; exact hy i y h))
    (fun y h hz => hH _ ((ht i _ (hm i h)).trans hz)) h₀ h₁
  choose L hL h using hall
  obtain ⟨z,hz⟩ := hcenters
  let one : index := ⟨z,hz⟩
  obtain ⟨B,hB⟩ := (Set.finite_range L).bddAbove
  have hle (i : index) : L i ≤ B := hB (Set.mem_range_self i)
  refine ⟨B,(hL one).trans_le (hle one),?_⟩
  intro l u scale hl hu hs p hp
  obtain ⟨z,hz,hsrc,hproj⟩ := hcoverage p (by rwa [neg_zero])
  let i : index := ⟨z,hz⟩
  let y := (C i).chart p
  have htgt : y ∈ (C i).chart.target := (C i).chart.map_source hsrc
  have ht' : y 0 ∈ Icc (0:ℝ) r := by rw [← ht i _ htgt,(C i).chart.left_inv hsrc]; exact hp
  have hin : y ∈ core i := ⟨(y 0,BoundaryModel.projection y),⟨ht',hproj⟩,gaussianCoordinates_inverse y⟩
  have hh := h i l u scale hl hu ((hle i).trans hs) y hin
  rwa [(C i).chart.left_inv hsrc] at hh

end JSPPenrose.FixedProfileJet.ExhaustionData
