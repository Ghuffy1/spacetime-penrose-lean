module

public import JSPPenrose.BoundaryGeneratorGraph
public import JSPPenrose.FiniteChartGraphSpace

/-!
The finite analytic partition gives a concrete linear map from smooth
manifold generators into a finite product of full-space weak H1 graphs.
Every component has a fixed compact support. Pulling the scalar values
back on their assigned chart domains reconstructs the original generator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {domain compact : Set M} {data : SmoothInitialData M}

def analyticGeneratorValue (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) : SpatialPoint → ℝ :=
  match patch with
  | .inl interiorPatch => zeroExtendedScalar
      (interiorSmoothCoordinateChart interiorPatch.center) (localizedScalar cutoff function)
  | .inr boundaryPatch => boundaryGeneratorValue boundaryPatch cutoff function

def analyticGeneratorComponent (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsubordinate : tsupport cutoff ⊆ patch.coordinates.domain) :
    smoothGenerators domain →ₗ[ℝ] H1amb (univ : Set SpatialPoint) := by
  cases patch with
  | inl interiorPatch =>
      exact interiorGeneratorGraph (interiorSmoothCoordinateChart interiorPatch.center) cutoff
        hcutoff hcompact (hsubordinate.trans inter_subset_left)
  | inr boundaryPatch => exact boundaryGeneratorGraph boundaryPatch cutoff hcutoff

theorem analyticGeneratorComponent_mem_W12
    (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsubordinate : tsupport cutoff ⊆ patch.coordinates.domain)
    (function : smoothGenerators domain) :
    analyticGeneratorComponent patch cutoff hcutoff hcompact hsubordinate function ∈
      W12 (univ : Set SpatialPoint) := by
  cases patch with
  | inl interiorPatch =>
      exact interiorGeneratorGraph_mem_W12
        (interiorSmoothCoordinateChart interiorPatch.center) cutoff hcutoff hcompact
        (hsubordinate.trans inter_subset_left) function
  | inr boundaryPatch => exact boundaryGeneratorGraph_mem_W12 boundaryPatch cutoff hcutoff function

theorem analyticGeneratorComponent_value_ae
    (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsubordinate : tsupport cutoff ⊆ patch.coordinates.domain)
    (function : smoothGenerators domain) :
    (analyticGeneratorComponent patch cutoff hcutoff hcompact hsubordinate function 0 :
      SpatialPoint → ℝ) =ᵐ[volume.restrict (univ : Set SpatialPoint)]
        analyticGeneratorValue patch cutoff function := by
  cases patch with
  | inl interiorPatch =>
      exact interiorGeneratorGraph_value_ae
        (interiorSmoothCoordinateChart interiorPatch.center) cutoff hcutoff hcompact
        (hsubordinate.trans inter_subset_left) function
  | inr boundaryPatch => exact boundaryGeneratorGraph_value_ae boundaryPatch cutoff hcutoff function

theorem analyticGeneratorComponent_fixed_support
    (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsubordinate : tsupport cutoff ⊆ patch.coordinates.domain) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ function : smoothGenerators domain,
      ∀ᵐ point ∂volume, point ∉ closedBall (0 : SpatialPoint) radius →
        (analyticGeneratorComponent patch cutoff hcutoff hcompact hsubordinate function 0 :
          SpatialPoint → ℝ) point = 0 := by
  cases patch with
  | inl interiorPatch =>
      exact interiorGeneratorGraph_fixed_support
        (interiorSmoothCoordinateChart interiorPatch.center) cutoff hcutoff hcompact
        (hsubordinate.trans inter_subset_left)
  | inr boundaryPatch => exact boundaryGeneratorGraph_fixed_support boundaryPatch cutoff hcutoff

theorem analyticGeneratorValue_coordinate
    (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) {point : M}
    (hpoint : point ∈ patch.coordinates.domain) :
    analyticGeneratorValue patch cutoff function (patch.coordinates.coordinate point) =
      localizedScalar cutoff function point := by
  cases patch with
  | inl interiorPatch =>
      exact zeroExtendedScalar_chart_apply (interiorSmoothCoordinateChart interiorPatch.center)
        (localizedScalar cutoff function) hpoint.1
  | inr boundaryPatch => exact boundaryGeneratorValue_patch_point boundaryPatch cutoff function hpoint

def analyticReconstructedPiece (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) : M → ℝ :=
  patch.coordinates.domain.indicator
    (analyticGeneratorValue patch cutoff function ∘ patch.coordinates.coordinate)

theorem analyticReconstructedPiece_eq_localized
    (patch : ScalarAnalyticPatchLabel data) (cutoff : M → ℝ)
    (hsubordinate : tsupport cutoff ⊆ patch.coordinates.domain)
    (function : smoothGenerators domain) :
    analyticReconstructedPiece patch cutoff function = localizedScalar cutoff function := by
  funext point
  by_cases hpoint : point ∈ patch.coordinates.domain
  · rw [analyticReconstructedPiece, indicator_of_mem hpoint]
    exact analyticGeneratorValue_coordinate patch cutoff function hpoint
  · have hzero : cutoff point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubordinate h))
    simp only [analyticReconstructedPiece, indicator_of_notMem hpoint,
      localizedScalar, hzero, zero_mul]

variable {index : Type*} [Fintype index]

def analyticGeneratorGraph
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain)
    (hcompact : ∀ i, HasCompactSupport (partition i)) :
    smoothGenerators domain →ₗ[ℝ] FiniteChartGraph.Ambient index where
  toFun function := WithLp.toLp 2 (fun i => analyticGeneratorComponent (patch i) (partition i)
    (partition i).contMDiff (hcompact i) (hsubordinate i) function)
  map_add' first second := by
    apply PiLp.ext
    intro i
    simpa only [PiLp.toLp_apply, PiLp.add_apply] using
      (analyticGeneratorComponent (patch i) (partition i) (partition i).contMDiff
        (hcompact i) (hsubordinate i)).map_add first second
  map_smul' scalar function := by
    apply PiLp.ext
    intro i
    simpa only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply] using
      (analyticGeneratorComponent (patch i) (partition i) (partition i).contMDiff
        (hcompact i) (hsubordinate i)).map_smul scalar function

theorem analyticGeneratorGraph_mem_W12
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (function : smoothGenerators domain) (i : index) :
    analyticGeneratorGraph partition patch hsubordinate hcompact function i ∈
      W12 (univ : Set SpatialPoint) :=
  analyticGeneratorComponent_mem_W12 (patch i) (partition i) (partition i).contMDiff
    (hcompact i) (hsubordinate i) function

theorem analyticGeneratorGraph_value_ae
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (function : smoothGenerators domain) (i : index) :
    (analyticGeneratorGraph partition patch hsubordinate hcompact function i 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SpatialPoint)]
        analyticGeneratorValue (patch i) (partition i) function :=
  analyticGeneratorComponent_value_ae (patch i) (partition i) (partition i).contMDiff
    (hcompact i) (hsubordinate i) function

theorem analyticGeneratorGraph_fixed_support
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain)
    (hcompact : ∀ i, HasCompactSupport (partition i)) :
    ∃ radius : index → ℝ, (∀ i, 0 < radius i) ∧
      ∀ i (function : smoothGenerators domain), ∀ᵐ point ∂volume,
        point ∉ closedBall (0 : SpatialPoint) (radius i) →
          (analyticGeneratorGraph partition patch hsubordinate hcompact function i 0 :
            SpatialPoint → ℝ) point = 0 := by
  classical
  choose radius hpositive hsupport using fun i =>
    analyticGeneratorComponent_fixed_support (patch i) (partition i) (partition i).contMDiff
      (hcompact i) (hsubordinate i) (domain := domain)
  exact ⟨radius, hpositive, hsupport⟩

theorem analyticGeneratorGraph_reconstruct
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain)
    (hdomain : domain ⊆ compact) (function : smoothGenerators domain) :
    (∑ i, analyticReconstructedPiece (patch i) (partition i) function) =
      (function : M → ℝ) := by
  calc
    (∑ i, analyticReconstructedPiece (patch i) (partition i) function) =
        ∑ i, localizedScalar (partition i) function := by
      apply Finset.sum_congr rfl
      intro i _
      exact analyticReconstructedPiece_eq_localized (patch i) (partition i) (hsubordinate i) function
    _ = ∑ i, (localizedGenerator partition i function : M → ℝ) := rfl
    _ = (function : M → ℝ) := sum_localizedGenerator partition hdomain function

theorem exists_actual_finite_analytic_generator_graph [T2Space M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact) :
    ∃ (indices : Finset M) (patch : indices → ScalarAnalyticPatchLabel data),
      ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M compact,
        ∃ hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain,
        ∃ hcompactSupport : ∀ i, HasCompactSupport (partition i),
          (∀ function : smoothGenerators compact, ∀ i,
            analyticGeneratorGraph partition patch hsubordinate hcompactSupport function i ∈
              W12 (univ : Set SpatialPoint)) ∧
          (∃ radius : indices → ℝ, (∀ i, 0 < radius i) ∧
            ∀ i (function : smoothGenerators compact), ∀ᵐ point ∂volume,
              point ∉ closedBall (0 : SpatialPoint) (radius i) →
                (analyticGeneratorGraph partition patch hsubordinate hcompactSupport function i 0 :
                  SpatialPoint → ℝ) point = 0) ∧
          ∀ function : smoothGenerators compact,
            (∑ i, analyticReconstructedPiece (patch i) (partition i) function) =
              (function : M → ℝ) := by
  obtain ⟨indices, patch, partition, hsubordinate, hcompactSupport, _hsum, _hnonnegative⟩ :=
    exists_finite_compact_analytic_partition endChart data compact hcompact
  refine ⟨indices, patch, partition, hsubordinate, hcompactSupport, ?_, ?_, ?_⟩
  · exact fun function i => analyticGeneratorGraph_mem_W12
      partition patch hsubordinate hcompactSupport function i
  · exact analyticGeneratorGraph_fixed_support partition patch hsubordinate hcompactSupport
  · exact analyticGeneratorGraph_reconstruct partition patch hsubordinate subset_rfl

end

end JSPPenrose.ManifoldMixedGraph
