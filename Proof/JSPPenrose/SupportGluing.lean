import JSPPenrose.SupportCommonPatch

/-! Transport of a supporting test through the unchanged open overlap and gluing along a covered rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}

variable (P : CommonPatch data base)

theorem CommonPatch.transfer (hp : p ∈ P.map.source)
    (hb : BoundAt data s k D p) (he : ∀ᶠ q in 𝓝 p, q ∈ D → P.map q ∈ F) :
    BoundAt base s k F (P.map p) := by
  intro e y hy h φ hφ hv hz ht
  have hx : e.chart.symm y ∈ P.map.target := by rw [h]; exact P.map.map_source hp
  have h' := P.pull_target hy hx
  have heq : (P.chart e).chart.symm y = p := by rw [P.inverse,h,P.map.left_inv hp]
  rw [← P.expansion h']
  apply hb _ _ h' heq _ hφ hv hz
  have hu := ((P.chart e).chart.continuousAt_symm h').tendsto
  rw [heq] at hu
  filter_upwards [hu.eventually he,ht,(P.chart e).chart.open_target.mem_nhds h'] with z he' ht' hz' hd
  have hf := he' hd
  rw [P.inverse,P.map.right_inv hz'.2] at hf
  exact ht' hf

theorem CommonPatch.glue (ha : ExpansionBound base s k A)
    (hd : ExpansionBound data s k D) (hp : D ∩ L ⊆ P.map.source)
    (hr : ∀ p ∈ D ∩ L, P.map p ∉ A → L ∈ 𝓝 p) :
    ExpansionBound base s k (A ∪ P.map '' (D ∩ L)) := by
  intro e y hy h
  suffices hb : BoundAt base s k (A ∪ P.map '' (D ∩ L)) (e.chart.symm y) from hb e y hy rfl
  by_cases hh : e.chart.symm y ∈ A
  · exact (ha.point hh).enlarge (Eventually.of_forall fun _ => Or.inl)
  obtain ⟨p,hp',he⟩ := h.resolve_left hh
  rw [← he] at hh ⊢
  refine P.transfer (hp hp') (hd.point hp'.1) ?_
  filter_upwards [hr p hp' hh] with q hq hd'
  exact Or.inr ⟨q,⟨hd',hq⟩,rfl⟩

theorem CommonPatch.glued_subset [T2Space N] (ha : ExpansionBound base s k A)
    (hd : ExpansionBound data s k D) (hp : D ∩ L ⊆ P.map.source)
    (hr : ∀ p ∈ D ∩ L, P.map p ∉ A → L ∈ 𝓝 p)
    (hc : IsCompact D) (hl : IsClosed L) (hA : IsClosed A)
    (hK : A ⊆ H) (hH : ∀ p ∈ D ∩ L, P.map p ∈ H) :
    A ∪ P.map '' (D ∩ L) ⊆ supportRegion base s k H := by
  have hcl := ((hc.inter_right hl).image_of_continuousOn (P.map.continuousOn.mono hp)).isClosed
  exact (P.glue ha hd hp hr).subset_region (hA.union hcl)
    (union_subset hK (image_subset_iff.mpr fun _ => hH _))

end JSPPenrose.FixedProfileJet.ExhaustionData
