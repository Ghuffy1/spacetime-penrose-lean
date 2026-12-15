import JSPPenrose.AMOuterSupportPatch
import JSPPenrose.AMOuterArrival
import JSPPenrose.AMOuterExhaust

/-! Nested approximants give disjoint sheets approaching every point of the free boundary. -/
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
variable [T2Space M] {I O : Set M}

namespace Approximation
variable (P : Approximation data s l k I O H)

def slices (c : SmoothCoordinateChart M) (n : ℕ) :=
  patch c (frontier (P.body n))

theorem slices_inside (c : SmoothCoordinateChart M) (n : ℕ) :
    P.slices c n ⊆ interior (patch c (supportRegion data s k H)) :=
  fun _ h => (patch_interior h.1).mpr (P.strict n ((P.compact n).isClosed.frontier_subset h.2))

theorem slices_disjoint (c : SmoothCoordinateChart M) :
    Pairwise (fun n m => Disjoint (P.slices c n) (P.slices c m)) := by
  have h : ∀ n m : ℕ, n < m → Disjoint (P.slices c n) (P.slices c m) := by
    intro n m hn
    exact Set.disjoint_left.mpr fun _ hx hy => hy.2.2
      (P.nested hn ((P.compact n).isClosed.frontier_subset hx.2))
  intro n m hn
  exact (lt_or_gt_of_ne hn).elim (h n m) fun hh => (h m n hh).symm

theorem meets (hf : FreeLevel data s k) (hp : p ∈ frontier (supportRegion data s k H))
    {U : Set M} (hU : IsPreconnected U) (hu : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop, (U ∩ frontier (P.body n)).Nonempty := by
  have hp' := (supportRegion_closed _ _ _ _).frontier_subset hp
  rw [← P.exhaust hf] at hp'
  obtain ⟨q,hq,hq'⟩ := ((mem_closure_iff_frequently.mp hp').and_eventually hu).exists
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq
  filter_upwards [eventually_ge_atTop i] with n hn
  exact frontier_point hU ⟨q,hq',P.increasing hn (interior_subset hi)⟩
    ⟨p,mem_of_mem_nhds hu,fun hh => hp.2 (P.strict n hh)⟩

theorem accumulates (hf : FreeLevel data s k) (hx : x ∈ c.chart.target) :
    Accumulates (P.slices c) (patch c (supportRegion data s k H)) x := by
  apply accumulates_of_hits
  filter_upwards [c.chart.open_target.mem_nhds hx] with y hy h V hV
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.chart.open_target.mem_nhds hy) hV)
  have hm := P.meets hf ((patch_frontier hy (supportRegion_closed _ _ _ _)).mp h)
    ((convex_ball y r).isPreconnected.image c.chart.symm
      (c.chart.continuousOn_symm.mono (hb.trans inter_subset_left)))
    (symm_image_nhds hy (ball_mem_nhds y hr))
  filter_upwards [hm] with n hn
  obtain ⟨q,⟨z,hz,rfl⟩,he⟩ := hn
  exact ⟨z,⟨(hb hz).1,he⟩,(hb hz).2⟩

include P in
theorem in_band (hp : p ∈ frontier (supportRegion data s k H)) :
    p ∈ interior (band I O) := by
  have hi : p ∉ I := fun hh => hp.2 (P.strict 0 (.inl hh))
  have ho := P.room.wall ((supportRegion_closed _ _ _ _).frontier_subset hp)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [isOpen_interior.mem_nhds ho,P.room.inner.isClosed.isOpen_compl.mem_nhds hi]
    with y hy he using ⟨interior_subset hy,fun h => he (interior_subset h)⟩

theorem level (n : ℕ) (hx : x ∈ c.chart.target) (hb : c.chart.symm x ∈ band I O) :
    x ∈ P.slices c n ↔ P.f n (c.chart.symm x) = P.z n := by
  refine ⟨fun h => (P.front n h.2).2.1,fun h => ?_⟩
  exact ⟨hx,(P.layer n).cut.front_of_level hb h⟩

end Approximation

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
