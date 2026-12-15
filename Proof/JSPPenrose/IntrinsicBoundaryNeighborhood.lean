module

public import JSPPenrose.IntrinsicBoundaryNeumann
public import JSPPenrose.BoundaryCoordinateVolume

/-!
An almost-everywhere coordinate representative gives an intrinsic local
representative on an open manifold neighborhood. The measure transfer
uses the actual boundary coordinate volume formula, including the null
flat face. Physical Neumann representatives therefore provide the local
data required for continuous representative gluing.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicBoundaryNeighborhoodMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicBoundaryNeighborhoodBorelSpace : BorelSpace M := ⟨rfl⟩

def coordinateNeighborhood {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (radius : ℝ) : Set M :=
  patch.coordinates.domain ∩ patch.coordinates.coordinate ⁻¹' ball patch.base radius

theorem isOpen_coordinateNeighborhood {data : SmoothInitialData M}
    (patch : BoundaryScalarPatch data) (radius : ℝ) :
    IsOpen (coordinateNeighborhood patch radius) :=
  patch.coordinates.coordinate_smooth.continuousOn.isOpen_inter_preimage
    patch.coordinates.domain_open isOpen_ball

theorem center_mem_coordinateNeighborhood {data : SmoothInitialData M}
    (patch : BoundaryScalarPatch data) {radius : ℝ} (hradius : 0 < radius) :
    patch.center.val ∈ coordinateNeighborhood patch radius := by
  refine ⟨patch.coordinates.center_mem_domain, ?_⟩
  have hcenter : patch.coordinates.coordinate patch.center.val = patch.base := by
    change patch.change.symm patch.base = patch.base
    exact patch.inverse_base
  change patch.coordinates.coordinate patch.center.val ∈ ball patch.base radius
  rw [hcenter]
  exact mem_ball_self hradius

theorem coordinate_representative_ae_on_intrinsic_neighborhood
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    (endChart : AsymptoticEnd M) (radius : ℝ)
    (value : M → ℝ) (representative : SpatialPoint → ℝ)
    (hvalue : representative
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        value ∘ patch.coordinates.parametrization) :
    representative ∘ patch.coordinates.coordinate
      =ᵐ[data.volume.restrict (coordinateNeighborhood patch radius)] value := by
  let density := fun coordinate : SpatialPoint =>
    ENNReal.ofReal (Real.sqrt (patch.regularityMetric coordinate).det)
  have hfaceNull : ∀ᵐ coordinate : SpatialPoint ∂volume,
      coordinate (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  have hcoordinateAE : ∀ᵐ coordinate : SpatialPoint ∂volume,
      coordinate ∈ ball patch.base radius ∩ range (𝓡∂ 3) →
        representative coordinate = value (patch.coordinates.parametrization coordinate) := by
    filter_upwards [(ae_restrict_iff' (isOpen_openUpperHalfBall 0 patch.base radius).measurableSet).mp
      hvalue, hfaceNull] with coordinate hequal hnonzero
    rintro ⟨hball, hmodel⟩
    have hnonnegative : 0 ≤ coordinate (0 : SpatialIndex) := by
      rw [range_modelWithCornersEuclideanHalfSpace] at hmodel
      exact hmodel
    exact hequal ⟨hball, lt_of_le_of_ne hnonnegative (Ne.symm hnonzero)⟩
  have hweighted : ∀ᵐ coordinate : SpatialPoint ∂(volume.withDensity density),
      coordinate ∈ ball patch.base radius ∩ range (𝓡∂ 3) →
        representative coordinate = value (patch.coordinates.parametrization coordinate) :=
    (withDensity_absolutelyContinuous volume density).ae_le hcoordinateAE
  have hcoordinateVolume : ∀ᵐ coordinate : SpatialPoint ∂patch.coordinateVolume,
      coordinate ∈ ball patch.base radius ∩ range (𝓡∂ 3) →
        representative coordinate = value (patch.coordinates.parametrization coordinate) := by
    rw [patch.coordinateVolume_eq endChart]
    exact ae_restrict_of_ae hweighted
  have hcoordinateMeasurable : AEMeasurable patch.coordinates.coordinate
      (data.volume.restrict patch.coordinates.domain) :=
    patch.coordinates.coordinate_smooth.continuousOn.aemeasurable
      patch.coordinates.domain_open.measurableSet
  have hpullback := ae_of_ae_map hcoordinateMeasurable hcoordinateVolume
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show coordinateNeighborhood patch radius ⊆ patch.coordinates.domain from inter_subset_left)
      hpullback,
    ae_restrict_mem (isOpen_coordinateNeighborhood patch radius).measurableSet]
    with point hequal hpoint
  have hmodel : patch.coordinates.coordinate point ∈ range (𝓡∂ 3) :=
    (patch.coordinates.coordinate_mapsTo hpoint.1).2
  have hresult := hequal ⟨hpoint.2, hmodel⟩
  rw [patch.coordinates.parametrization_coordinate point hpoint.1] at hresult
  exact hresult

theorem coordinate_representative_contMDiffOn_intrinsic_neighborhood
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (radius : ℝ) (representative : SpatialPoint → ℝ)
    (hsmooth : ∀ coordinate ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) coordinate) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (representative ∘ patch.coordinates.coordinate) (coordinateNeighborhood patch radius) := by
  have hmaps : MapsTo patch.coordinates.coordinate (coordinateNeighborhood patch radius)
      (ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
    intro point hpoint
    refine ⟨hpoint.2, ?_⟩
    have hmodel := (patch.coordinates.coordinate_mapsTo hpoint.1).2
    simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using hmodel
  have hrepresentative : ContDiffOn ℝ ∞ representative
      (ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
    fun coordinate hcoordinate => (hsmooth coordinate hcoordinate).mono inter_subset_right
  exact hrepresentative.contMDiffOn.comp
    (patch.coordinates.coordinate_smooth.mono inter_subset_left) hmaps

theorem exists_intrinsic_neighborhood_of_coordinate_representative
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    (endChart : AsymptoticEnd M) {domain : Set M} {radius : ℝ} (hradius : 0 < radius)
    (hinside : ∀ coordinate ∈ ball patch.base radius ∩ range (𝓡∂ 3),
      patch.coordinates.parametrization coordinate ∈ domain)
    (value : M → ℝ) (representative : SpatialPoint → ℝ)
    (hvalue : representative
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        value ∘ patch.coordinates.parametrization)
    (hsmooth : ∀ coordinate ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) coordinate) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ patch.center.val ∈ neighborhood ∧
      neighborhood ⊆ domain ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
        (representative ∘ patch.coordinates.coordinate) neighborhood ∧
      ContinuousOn (representative ∘ patch.coordinates.coordinate) neighborhood ∧
      (representative ∘ patch.coordinates.coordinate =ᵐ[data.volume.restrict neighborhood] value) := by
  have hsubset : coordinateNeighborhood patch radius ⊆ domain := by
    intro point hpoint
    have hmodel := (patch.coordinates.coordinate_mapsTo hpoint.1).2
    have hinsidePoint := hinside (patch.coordinates.coordinate point) ⟨hpoint.2, hmodel⟩
    rwa [patch.coordinates.parametrization_coordinate point hpoint.1] at hinsidePoint
  have hlocal := coordinate_representative_contMDiffOn_intrinsic_neighborhood
    patch radius representative hsmooth
  exact ⟨coordinateNeighborhood patch radius, isOpen_coordinateNeighborhood patch radius,
    center_mem_coordinateNeighborhood patch hradius, hsubset, hlocal, hlocal.continuousOn,
    coordinate_representative_ae_on_intrinsic_neighborhood data patch endChart radius
      value representative hvalue⟩

theorem exists_smooth_intrinsic_neumann_neighborhood_at_boundary_point
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (point : BoundaryPoint M) (hpoint : point.val ∈ domain)
    (endChart : AsymptoticEnd M) (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift.continuous hregularizer.continuous hforcing.continuous hlift function)
          (IntrinsicH1.valueMap data hcompact test)) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point.val ∈ neighborhood ∧
      neighborhood ⊆ domain ∧
      ∃ representative : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative neighborhood ∧
        ContinuousOn representative neighborhood ∧
        (representative =ᵐ[data.volume.restrict neighborhood]
          (IntrinsicH1.valueMap data hcompact function : M → ℝ)) ∧
        mvfderiv (I := 𝓡∂ 3) representative point.val
          (data.boundaryUnitNormal.value point) = 0 ∧
        mvfderiv (I := 𝓡∂ 3) (fun other => representative other + lift other) point.val
          (data.boundaryUnitNormal.value point) =
            mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) := by
  obtain ⟨patch, hcenter, radius, hradius, _hradiusPatch, hinside, coordinateRepresentative,
    hvalue, hsmooth, _hcoordinateNormal, _hlocalAt, hnormal, hliftNormal⟩ :=
    exists_smooth_intrinsic_neumann_at_boundary_point data hcompact hopen point hpoint
      endChart drift regularizer forcing lift hdrift hregularizer hforcing hlift
      hregularizerPositive function hequation
  obtain ⟨neighborhood, hneighborhood, hmember, hsubset, hlocal, hcontinuous, hequal⟩ :=
    exists_intrinsic_neighborhood_of_coordinate_representative data patch endChart hradius hinside
      (IntrinsicH1.valueMap data hcompact function : M → ℝ) coordinateRepresentative hvalue hsmooth
  have hpointMember : point.val ∈ neighborhood := by
    simpa only [hcenter] using hmember
  exact ⟨neighborhood, hneighborhood, hpointMember, hsubset,
    coordinateRepresentative ∘ patch.coordinates.coordinate, hlocal, hcontinuous, hequal,
    hnormal, hliftNormal⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE
