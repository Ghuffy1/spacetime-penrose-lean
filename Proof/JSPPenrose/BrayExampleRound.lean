import JSPPenrose.CoordinateSphereGeometry
import JSPPenrose.SchwarzExampleChart
import JSPPenrose.SmoothEnclosingSurface

/-! Coordinate spheres in the exterior give smooth enclosing surfaces.
The enclosed region includes any separate compact components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] [T2Space X]

namespace Base
variable (B : Base X) {r : ℝ}

theorem round_range (hr : 1 < r) :
    range (B.e.coordinateSphereMap r) = {p : X | ‖B.x p‖ = r} := by
  have h : B.e.radius < r := B.rad.trans_lt hr
  have he : range (B.e.coordinateSphereMap r) =
      B.e.chart.source ∩ {p : X | ‖B.e.chart p‖ = r} := B.e.coordinateSphere_range r h
  rw [he]
  ext p
  constructor
  · rintro ⟨hp,hn⟩
    change ‖B.x p‖ = r
    rw [← B.chart hp]
    exact hn
  intro hn
  change ‖B.x p‖ = r at hn
  have hp : p ∈ B.C := by
    by_contra ho
    obtain ⟨a,ha,he⟩ := B.other
    rw [he p ho,ha] at hn
    exact hr.ne hn
  have hs := (B.inside p).mpr ⟨hp,hr.trans_eq hn.symm⟩
  exact ⟨hs,by change ‖B.e.chart p‖ = r; rw [B.chart hs,hn]⟩

omit [T2Space X] in
theorem round_surface (hr : 1 < r) :
    ∃ S : SmoothClosedSurface X, S.carrier = range (B.e.coordinateSphereMap r) := by
  have h : B.e.radius < r := B.rad.trans_lt hr
  let f := B.e.coordinateSphereMap r
  have he : Topology.IsEmbedding f := B.e.coordinateSphereMap_isEmbedding h
  let e := he.toHomeomorph.symm
  let := SurfaceChartTransport.chartedSpace e
  let := SurfaceChartTransport.isManifold e
  let E := SurfaceChartTransport.diffeomorph e
  have heq : f ∘ e = (Subtype.val : range f → X) :=
    funext fun p => congrArg Subtype.val (he.toHomeomorph.apply_symm_apply p)
  have hs : ContMDiff (𝓡 2) I₃ ∞ f := B.e.coordinateSphereMap_smooth h
  refine ⟨{ carrier := range f
            isCompact := isCompact_range hs.continuous
            inclusion_smooth := ?_
            differential_injective := ?_ },rfl⟩
  · rw [← heq]
    exact hs.comp E.contMDiff
  intro p
  rw [← heq,mfderiv_comp p (hs.mdifferentiable (by simp) (e p))
    (E.mdifferentiable (by simp) p)]
  exact (B.e.coordinateSphereMap_differential_injective h (e p)).comp
    (E.isInvertible_mfderiv (by simp)).injective

theorem round_cut (hr : 1 < r) :
    ∃ S : SmoothClosedSurface X, S.Encloses ((I₃).boundary X) ∧
      S.carrier = range (B.e.coordinateSphereMap r) := by
  obtain ⟨S,he⟩ := B.round_surface hr
  let K := B.x ⁻¹' closedBall (0 : V) r
  have hk : IsCompact K := B.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hK (p : X) : p ∈ K ↔ ‖B.x p‖ ≤ r := by
    rw [show p ∈ K ↔ B.x p ∈ closedBall (0 : V) r from Iff.rfl,
      mem_closedBall,dist_zero_right]
  refine ⟨S,⟨K,hk,?_,?_,?_⟩,he⟩
  · intro p hp
    rw [hK,((B.onBoundary p).mp hp).2]
    exact hr.le
  · rw [he,B.round_range hr]
    exact fun p hp => (hK p).mpr (le_of_eq hp)
  rw [he,B.round_range hr]
  intro p hp
  refine le_antisymm ((hK p).mp (hk.isClosed.frontier_subset hp)) ?_
  by_contra! hl
  have hi : p ∈ interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [B.regular.continuous.norm.continuousAt (gt_mem_nhds hl)] with q hq
    exact (hK q).mpr (le_of_lt hq)
  exact hp.2 hi

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
