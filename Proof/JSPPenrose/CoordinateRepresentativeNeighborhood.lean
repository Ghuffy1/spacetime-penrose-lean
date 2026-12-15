module

public import JSPPenrose.LocalCoordinateVolumeFormula
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
Euclidean local representatives in an interior smooth chart pull back to
intrinsic representatives on an open manifold neighborhood. The actual
coordinate volume formula transfers their almost-everywhere identities.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal

namespace JSPPenrose.SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance coordinateRepresentativeMeasurableSpace : MeasurableSpace M := borel M
local instance coordinateRepresentativeBorelSpace : BorelSpace M := ⟨rfl⟩

def representativeNeighborhood (chart : SmoothCoordinateChart M) (region : Set SpatialPoint) : Set M :=
  chart.chart.source ∩ chart.chart ⁻¹' region

theorem isOpen_representativeNeighborhood (chart : SmoothCoordinateChart M)
    {region : Set SpatialPoint} (hregion : IsOpen region) :
    IsOpen (chart.representativeNeighborhood region) :=
  chart.chart.isOpen_inter_preimage hregion

theorem representative_ae_on_intrinsic_neighborhood
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (function : M → ℝ) (representative : SpatialPoint → ℝ)
    (hequal : representative =ᵐ[volume.restrict region] function ∘ chart.chart.symm) :
    representative ∘ chart.chart =ᵐ[data.volume.restrict (chart.representativeNeighborhood region)] function := by
  let density := fun point => ENNReal.ofReal (chart.volumeDensity data point)
  have hcoordinate : ∀ᵐ point : SpatialPoint ∂volume,
      point ∈ region → representative point = function (chart.chart.symm point) :=
    (ae_restrict_iff' hregion.measurableSet).mp hequal
  have hweighted : ∀ᵐ point : SpatialPoint ∂(volume.withDensity density),
      point ∈ region → representative point = function (chart.chart.symm point) :=
    (withDensity_absolutelyContinuous volume density).ae_le hcoordinate
  have hpushforward : ∀ᵐ point : SpatialPoint ∂chart.coordinateVolume data,
      point ∈ region → representative point = function (chart.chart.symm point) := by
    rw [chart.coordinateVolume_eq data hinterior]
    exact ae_restrict_of_ae hweighted
  have hmeasurable : AEMeasurable chart.chart (data.volume.restrict chart.chart.source) :=
    chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet
  have hpullback := ae_of_ae_map hmeasurable hpushforward
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show chart.representativeNeighborhood region ⊆ chart.chart.source from inter_subset_left) hpullback,
    ae_restrict_mem (chart.isOpen_representativeNeighborhood hregion).measurableSet]
    with point hpoint hmember
  have hvalue := hpoint hmember.2
  rw [chart.chart.left_inv hmember.1] at hvalue
  exact hvalue

theorem representative_contMDiffOn_intrinsic_neighborhood
    (chart : SmoothCoordinateChart M) {region : Set SpatialPoint} (hregion : IsOpen region)
    (order : ℕ∞ω) (horder : order ≤ ((⊤ : ℕ∞) : ℕ∞ω)) (representative : SpatialPoint → ℝ)
    (hsmooth : ContDiffOn ℝ order representative region) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) order (representative ∘ chart.chart)
      (chart.representativeNeighborhood region) := by
  intro point hpoint
  have hlocal : ContDiffAt ℝ order representative (chart.chart point) :=
    hsmooth.contDiffAt (hregion.mem_nhds hpoint.2)
  exact hlocal.comp_contMDiffWithinAt
    (((chart.chart_smooth point hpoint.1).of_le horder).mono inter_subset_left)

theorem exists_intrinsic_neighborhood_of_coordinate_representative
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {region : Set SpatialPoint} (hregion : IsOpen region)
    {domain : Set M} (hinside : ∀ coordinate ∈ region, chart.chart.symm coordinate ∈ domain)
    {center : M} (hcenter : center ∈ chart.chart.source) (hcenterRegion : chart.chart center ∈ region)
    (order : ℕ∞ω) (horder : order ≤ ((⊤ : ℕ∞) : ℕ∞ω))
    (function : M → ℝ) (representative : SpatialPoint → ℝ)
    (hsmooth : ContDiffOn ℝ order representative region)
    (hequal : representative =ᵐ[volume.restrict region] function ∘ chart.chart.symm) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) order (representative ∘ chart.chart) neighborhood ∧
      ContinuousOn (representative ∘ chart.chart) neighborhood ∧
      (representative ∘ chart.chart =ᵐ[data.volume.restrict neighborhood] function) := by
  have hsubset : chart.representativeNeighborhood region ⊆ domain := by
    intro point hpoint
    have hmember := hinside (chart.chart point) hpoint.2
    rwa [chart.chart.left_inv hpoint.1] at hmember
  have hlocal := chart.representative_contMDiffOn_intrinsic_neighborhood hregion order horder representative hsmooth
  exact ⟨chart.representativeNeighborhood region, chart.isOpen_representativeNeighborhood hregion,
    ⟨hcenter, hcenterRegion⟩, hsubset, hlocal, hlocal.continuousOn,
    chart.representative_ae_on_intrinsic_neighborhood data hinterior hregion function representative hequal⟩

end JSPPenrose.SmoothCoordinateChart
