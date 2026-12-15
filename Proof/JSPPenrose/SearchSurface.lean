import JSPPenrose.SearchFace
import JSPPenrose.SurfaceOpenRestriction
import JSPPenrose.SurfaceOutwardNormal

/-! Canonical outward normals and restriction to any open component of a regular search boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

theorem SearchFace.restrict (h : SearchFace N H) (U : TopologicalSpace.Opens S) :
    SearchFace (N.openRestriction U) H := by
  refine ⟨fun z => h.frontier z.val,?_⟩
  intro z
  obtain ⟨g,hg,hg',hz,hsub,hn⟩ := h.defining z.val
  exact ⟨g,hg,hg',hz,hsub,(continuous_subtype_val.continuousAt (x:=z)).eventually hn⟩

theorem SignedSearch.face (hs : SignedSearch data B σ k μ H)
    (hr : closure (interior (supportRegion data σ.factor k H)) = supportRegion data σ.factor k H)
    (he : frontier (supportRegion data σ.factor k H) = Set.range Y.map) :
    SearchFace (Y.outwardUnitNormal (data.traceShift σ k) _ hr he
      (fun z => hs.interior_point (he.symm ▸ mem_range_self z))) H := by
  have hi : ∀ z, (𝓡∂ 3).IsInteriorPoint (Y.map z) :=
    fun z => hs.interior_point (he.symm ▸ mem_range_self z)
  refine ⟨fun z => he.symm ▸ mem_range_self z,?_⟩
  intro z
  have hf := Y.outwardDefiningFunction_spec _ hr he hi z
  obtain ⟨hg,hg',hsub,hface⟩ := hf.self_of_nhds
  refine ⟨Y.outwardDefiningFunction _ hr he hi z,hg,hg',hface.mp (mem_range_self z),
    hf.mono (fun _ h => h.2.2.1),?_⟩
  filter_upwards [Y.smoothEmbedding.contMDiff.continuous.continuousAt.eventually
    (eventually_eventually_nhds.mpr hf)] with y hy
  exact (Y.outwardUnitNormal_value_eq (data.traceShift σ k) _ hr he hi y hy).symm

end JSPPenrose.FixedProfileJet.ExhaustionData
