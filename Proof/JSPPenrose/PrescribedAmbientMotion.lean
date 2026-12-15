module

public import JSPPenrose.FiniteChartMotion
public import JSPPenrose.CoordinateVectorExtension
public import JSPPenrose.CompactInteriorChartPartition

/-!
A finite compact chart partition realizes a smooth ambient vector field
on a prescribed compact interior set as the initial velocity of one
jointly smooth family of global closed embeddings.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped Topology ContDiff Manifold BigOperators

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace CompactChartMotion

theorem velocity_eq_of_coordinateVectorExtension
    (chart : SmoothCoordinateChart M) (field : SpatialVectorField M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (field point)))
    (hcompact : IsCompact (closure {point : M | field point ≠ 0}))
    (hsource : closure {point : M | field point ≠ 0} ⊆ chart.chart.source)
    (point : M) :
    let coordinate := chart.coordinateVectorExtension field
    let motion : CompactChartMotion M := {
      chart := chart
      vector := coordinate
      vector_smooth := chart.coordinateVectorExtension_contDiff field hsmooth hcompact hsource
      vector_compact := chart.coordinateVectorExtension_hasCompactSupport field hcompact hsource
      support_target := (chart.coordinateVectorExtension_support field hcompact hsource).trans
        (by rintro _ ⟨original, horiginal, rfl⟩; exact chart.chart.map_source (hsource horiginal)) }
    motion.velocity point = field point := by
  dsimp only
  let coordinate := chart.coordinateVectorExtension field
  let motion : CompactChartMotion M := {
    chart := chart
    vector := coordinate
    vector_smooth := chart.coordinateVectorExtension_contDiff field hsmooth hcompact hsource
    vector_compact := chart.coordinateVectorExtension_hasCompactSupport field hcompact hsource
    support_target := (chart.coordinateVectorExtension_support field hcompact hsource).trans
      (by rintro _ ⟨original, horiginal, rfl⟩; exact chart.chart.map_source (hsource horiginal)) }
  change motion.velocity point = field point
  by_cases hpoint : point ∈ chart.chart.source
  · have hderivative := chart.compactVectorMotion_hasMFDerivAt_zero coordinate hpoint
    have h := congrArg (fun derivative : ℝ →L[ℝ] SpatialTangent point => derivative (1 : ℝ)) hderivative.mfderiv
    change mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => chart.compactVectorMotion coordinate parameter point) 0 (1 : ℝ) = _
    calc
      _ = ((1 : ℝ →L[ℝ] ℝ).smulRight
          (chart.inverseDifferential (chart.chart point) (coordinate (chart.chart point)))) (1 : ℝ) := h
      _ = chart.inverseDifferential (chart.chart point) (coordinate (chart.chart point)) := by
        change (1 : ℝ) • chart.inverseDifferential (chart.chart point)
          (coordinate (chart.chart point)) = _
        exact one_smul ℝ _
      _ = field point := chart.coordinateVectorExtension_inverse field hpoint
  · have hcurve : (fun parameter : ℝ => motion.map parameter point) = fun _ => point := by
      funext parameter
      exact ChartLocalization.localize_of_not_mem _ _ hpoint
    have hfield : field point = 0 := by
      by_contra hnonzero
      exact hpoint (hsource (subset_closure hnonzero))
    change mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun parameter : ℝ => motion.map parameter point) 0 (1 : ℝ) = _
    rw [hcurve, mfderiv_const, zero_apply, hfield]

end CompactChartMotion

private theorem finiteChartMotion_velocity_map {index : Type*}
    (indices : List index) (motions : index → CompactChartMotion M) (point : M) :
    FiniteChartMotion.velocity (indices.map motions) point =
      (indices.map (fun i => (motions i).velocity point)).sum := by
  induction indices with
  | nil => rfl
  | cons first rest ih =>
    simpa only [List.map_cons, FiniteChartMotion.velocity, List.sum_cons, ih]

theorem exists_prescribed_ambient_motion
    (compact : Set M) (hcompact : IsCompact compact)
    (hinterior : compact ⊆ (𝓡∂ 3).interior M)
    (field : SpatialVectorField M)
    (hfield : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (field point))) :
    ∃ (radius : ℝ) (motionSet : Set M) (family : ℝ → M → M),
      0 < radius ∧ IsCompact motionSet ∧ family 0 = id ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
        (Function.uncurry family) (Ioo (-radius) radius ×ˢ univ) ∧
      (∀ parameter, |parameter| < radius →
        IsClosedEmbedding (family parameter) ∧
        ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (family parameter) point)) ∧
      (∀ parameter point, point ∉ motionSet → family parameter point = point) ∧
      ∀ point ∈ compact, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun parameter => family parameter point) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (field point)) := by
  classical
  obtain ⟨indices, charts, partition, hpartitionCompact, hpartitionSource, _hchartInterior, hsum⟩ :=
    exists_compact_interior_chart_partition compact hcompact hinterior
  let piece : indices → SpatialVectorField M := fun i point => partition i point • field point
  have hpieceSmooth (i : indices) : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (piece i point)) :=
    (partition i).contMDiff.smul_section hfield
  have hpieceSupport (i : indices) : closure {point : M | piece i point ≠ 0} ⊆ tsupport (partition i) := by
    apply closure_mono
    intro point hpoint
    change partition i point ≠ 0
    intro hzero
    exact hpoint (by simp only [piece, hzero, zero_smul])
  have hpieceCompact (i : indices) : IsCompact (closure {point : M | piece i point ≠ 0}) :=
    (hpartitionCompact i).of_isClosed_subset isClosed_closure (hpieceSupport i)
  have hpieceSource (i : indices) : closure {point : M | piece i point ≠ 0} ⊆ (charts i).chart.source :=
    (hpieceSupport i).trans (hpartitionSource i)
  let motions : indices → CompactChartMotion M := fun i => {
    chart := charts i
    vector := (charts i).coordinateVectorExtension (piece i)
    vector_smooth := (charts i).coordinateVectorExtension_contDiff (piece i)
      (hpieceSmooth i) (hpieceCompact i) (hpieceSource i)
    vector_compact := (charts i).coordinateVectorExtension_hasCompactSupport (piece i)
      (hpieceCompact i) (hpieceSource i)
    support_target := ((charts i).coordinateVectorExtension_support (piece i)
      (hpieceCompact i) (hpieceSource i)).trans (by
        rintro _ ⟨point, hpoint, rfl⟩
        exact (charts i).chart.map_source (hpieceSource i hpoint)) }
  have hvelocity (i : indices) (point : M) : (motions i).velocity point = piece i point :=
    CompactChartMotion.velocity_eq_of_coordinateVectorExtension (charts i) (piece i)
      (hpieceSmooth i) (hpieceCompact i) (hpieceSource i) point
  let list := (Finset.univ : Finset indices).toList.map motions
  refine ⟨FiniteChartMotion.radius list, FiniteChartMotion.motionSet list, FiniteChartMotion.map list,
    FiniteChartMotion.radius_pos list, FiniteChartMotion.motionSet_compact list,
    funext (FiniteChartMotion.map_zero list), FiniteChartMotion.joint_smooth list,
    (fun parameter hparameter => FiniteChartMotion.map_regular list hparameter),
    (fun parameter point hpoint => FiniteChartMotion.map_eq_self_off list parameter hpoint), ?_⟩
  intro point hpoint
  have hsumVelocity : FiniteChartMotion.velocity list point = field point := by
    rw [show list = (Finset.univ : Finset indices).toList.map motions from rfl,
      finiteChartMotion_velocity_map, Finset.sum_map_toList]
    simp only [hvelocity, piece]
    rw [← Finset.sum_smul, hsum point hpoint, one_smul]
  simpa only [hsumVelocity] using FiniteChartMotion.initial_velocity list point

end

end JSPPenrose
