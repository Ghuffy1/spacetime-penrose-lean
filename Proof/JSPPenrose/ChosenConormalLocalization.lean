module

public import JSPPenrose.ContinuousConormalDriftEquation

/-! Localization of one global mixed solution with its specified representative.
The original surface measure and signed bulk and drift terms are transported
using the same boundary test generator and the same local Sobolev graph. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section
open Bundle Filter Manifold MeasureTheory Metric Set
open NeumannReflection ManifoldMixedGraph EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance chosenCoordinateMeasurableSpace : MeasurableSpace M := borel M
local instance chosenCoordinateBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The principal matrix on the selected closed half ball is continuous already
from the order-zero intrinsic coefficient data on the original domain. -/
theorem continuous_principalMatrix_on_inner_half_ball (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) {domain : Set M}
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    {r : ℝ} (hr : r < patch.radius)
    (hinside : ∀ y ∈ closedBall patch.base r ∩ range (𝓡∂ 3), patch.coordinates.parametrization y ∈ domain)
    (row column : SpatialIndex) :
    ContinuousOn (fun y => patch.principalMatrix data coefficient.tensor coefficient.weight y row column)
      (closedBall patch.base r ∩ closedUpperHalfSpace 0) := by
  intro y hy
  have hrange : y ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hy.2
  have hcoords := patch.parametrization_mem_domain_of_mem_open_ball
    (closedBall_subset_ball hr hy.1) hrange
  have horig := hinside y ⟨hy.1, hrange⟩
  have hpair := SmoothInitialData.tensorEvaluation_contMDiffAt_zero
    (coefficient.tensor_continuous _ horig)
    ((patch.coordinateCovectorGradient_smoothAt data row hcoords).of_le (by simp))
    ((patch.coordinateCovectorGradient_smoothAt data column hcoords).of_le (by simp))
  have ht : closedBall patch.base r ∩ closedUpperHalfSpace 0 ⊆ patch.coordinates.target := by
    intro z hz
    refine ⟨closedBall_subset_closedBall hr.le hz.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hz.2
  exact ((continuousAt_const.mul (coefficient.weight_continuous_at _ horig)).mul
    hpair.continuousAt).comp_continuousWithinAt ((patch.coordinates.parametrization_smooth.continuousOn.mono ht) y hy)

/-- The actual metric density preserves continuity of the principal entries
and of the bulk source up to the closed physical half ball. -/
theorem continuous_weighted_fields_on_inner_half_ball (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) {domain : Set M}
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (source : M → ℝ) (hsource : ContinuousOn source domain) {r : ℝ} (hr : r < patch.radius)
    (hinside : ∀ y ∈ closedBall patch.base r ∩ range (𝓡∂ 3), patch.coordinates.parametrization y ∈ domain) :
    (∀ row column, ContinuousOn
      (fun y => patch.weightedPrincipal data coefficient.tensor coefficient.weight y row column)
      (closedBall patch.base r ∩ closedUpperHalfSpace 0)) ∧
    ContinuousOn (patch.weightedSource data source) (closedBall patch.base r ∩ closedUpperHalfSpace 0) := by
  let H := closedBall patch.base r ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hparameter : ContinuousOn patch.coordinates.parametrization H :=
    patch.coordinates.parametrization_smooth.continuousOn.mono (by
      intro y hy
      refine ⟨closedBall_subset_closedBall hr.le hy.1, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hy.2)
  have hmap : MapsTo patch.coordinates.parametrization H domain := by
    intro y hy
    apply hinside
    refine ⟨hy.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hy.2
  have hdens : ContinuousOn (fun y => Real.sqrt (patch.regularityMetric data y).det) H :=
    (show Continuous (fun tensor : CovariantTensor => Real.sqrt tensor.det) from
      continuous_id.matrix_det.sqrt).comp_continuousOn
        (patch.regularityMetric_continuousOn data (hr.le.trans patch.radius_le_outerRadius))
  constructor
  · intro i j
    exact hdens.mul (patch.continuous_principalMatrix_on_inner_half_ball data coefficient hr hinside i j)
  · exact hdens.mul (hsource.comp hparameter hmap)

/-- Localize the original global generator equation for the specified solution
and transport its specified representative, on every smaller positive radius, given equality only over the domain. -/
theorem all_smaller_graphs_with_original_surface_equation (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (hcenter : patch.center.val ∈ domain)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (source : M → ℝ) (hsource : ContinuousOn source domain) (field : SpatialVectorField M)
    (hfield : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (load : M → ℝ) (solution : IntrinsicH1 data domain hcompact)
    (Z : M → ℝ) (hZ : (IntrinsicH1.valueMap data hcompact solution : M → ℝ)
      =ᵐ[data.volume.restrict domain] Z)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact solution test =
        -(∫ point in domain, source point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (field point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M,
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point * load point
            ∂data.surfaceAreaMeasure)) :
    ∃ r₀ > (0 : ℝ), r₀ < patch.radius ∧ ∀ radius, 0 < radius → radius ≤ r₀ →
    (∀ point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3), patch.coordinates.parametrization point ∈ domain) ∧
    ∃ graph : H1amb (openUpperHalfBall 0 patch.base radius),
      graph ∈ W12 (openUpperHalfBall 0 patch.base radius) ∧
      (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        Z ∘ patch.coordinates.parametrization ∧
    MemLp (patch.weightedSource data source) 2
      (volume.restrict (openUpperHalfBall 0 patch.base radius)) ∧
    ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall 0 patch.base radius,
          patch.weightedPrincipal data coefficient.tensor coefficient.weight point row column *
            graph row.succ point * partialD column test point) +
      (∫ point in openUpperHalfBall 0 patch.base radius,
        inner ℝ (patch.weightedDrift data field point) (gradient test point)) =
      -(∫ point in openUpperHalfBall 0 patch.base radius,
        patch.weightedSource data source point * test point) -
      (∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          patch.weightedBoundaryLoad data load
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) := by
  obtain ⟨r₀, hr₀, h₀patch, h₀inside, inv, hmeas, h₀inv, C, hC, h₀dom, _⟩ :=
    patch.exists_local_H1_coordinates data hcompact hopen hcenter
  refine ⟨r₀, hr₀, h₀patch, ?_⟩
  intro radius hradius hsmall
  have hpatch := lt_of_le_of_lt hsmall h₀patch
  have hinside (y) (hy : y ∈ closedBall patch.base radius ∩ range (𝓡∂ 3)) :=
    h₀inside y ⟨closedBall_subset_closedBall hsmall hy.1, hy.2⟩
  have hsub : openUpperHalfBall 0 patch.base radius ⊆ openUpperHalfBall 0 patch.base r₀ :=
    fun _ hy => ⟨ball_subset_ball hsmall hy.1, hy.2⟩
  have hinv (y) (hy : y ∈ openUpperHalfBall 0 patch.base radius) := h₀inv y (hsub hy)
  have hdom := (Measure.map_mono (Measure.restrict_mono_set volume hsub) hmeas).trans h₀dom
  obtain ⟨graph, hW, _hclass, hvalue, hpartial⟩ := patch.exists_bounded_H1_pullback data hcompact
    hradius (hpatch.le.trans patch.radius_le_outerRadius) inv hmeas hinv C hC hdom
  let P := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  have hquasi : QuasiMeasurePreserving inv (volume.restrict P) data.volume :=
    ⟨hmeas.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdom⟩
  have hreps : ∀ᵐ x ∂data.volume, x ∈ domain →
      (IntrinsicH1.valueMap data hcompact solution : M → ℝ) x = Z x :=
    (ae_restrict_iff' hopen.measurableSet).mp hZ
  have hpull := hquasi.tendsto_ae.eventually hreps
  refine ⟨hinside, graph solution, hW solution, ?_, ?_⟩
  · filter_upwards [hvalue solution, hpull,
      ae_restrict_mem (isOpen_openUpperHalfBall 0 patch.base radius).measurableSet] with y h1 h2 hy
    have hrange : y ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show (0 : ℝ) < y 0 from hy.2).le
    have hpoint := hinside y ⟨ball_subset_closedBall hy.1, hrange⟩
    rw [hinv y hy] at h2
    exact h1.trans (h2 hpoint)
  · exact patch.continuous_conormal_drift_equation_of_intrinsic data endChart hopen hcompact
      coefficient hradius hpatch hinside
      (patch.continuous_principalMatrix_on_inner_half_ball data coefficient hpatch hinside)
      graph hpartial source hsource field hfield load solution hequation

/-- Localize the original global generator equation for the specified solution
and transport its specified representative, given equality only over the domain. -/
theorem exists_local_graph_with_original_surface_equation (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (hcenter : patch.center.val ∈ domain)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (source : M → ℝ) (hsource : ContinuousOn source domain) (field : SpatialVectorField M)
    (hfield : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (load : M → ℝ) (solution : IntrinsicH1 data domain hcompact)
    (Z : M → ℝ) (hZ : (IntrinsicH1.valueMap data hcompact solution : M → ℝ)
      =ᵐ[data.volume.restrict domain] Z)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact solution test =
        -(∫ point in domain, source point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (field point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M,
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point * load point
            ∂data.surfaceAreaMeasure)) :
    ∃ radius > (0 : ℝ), radius < patch.radius ∧
    (∀ point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3), patch.coordinates.parametrization point ∈ domain) ∧
    ∃ graph : H1amb (openUpperHalfBall 0 patch.base radius),
      graph ∈ W12 (openUpperHalfBall 0 patch.base radius) ∧
      (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        Z ∘ patch.coordinates.parametrization ∧
    MemLp (patch.weightedSource data source) 2
      (volume.restrict (openUpperHalfBall 0 patch.base radius)) ∧
    ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall 0 patch.base radius,
          patch.weightedPrincipal data coefficient.tensor coefficient.weight point row column *
            graph row.succ point * partialD column test point) +
      (∫ point in openUpperHalfBall 0 patch.base radius,
        inner ℝ (patch.weightedDrift data field point) (gradient test point)) =
      -(∫ point in openUpperHalfBall 0 patch.base radius,
        patch.weightedSource data source point * test point) -
      (∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          patch.weightedBoundaryLoad data load
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) := by
  obtain ⟨r, hr, hp, hall⟩ := patch.all_smaller_graphs_with_original_surface_equation data endChart
    hopen hcompact hcenter coefficient source hsource field hfield load solution Z hZ hequation
  exact ⟨r, hr, hp, hall r hr le_rfl⟩

end
end JSPPenrose.ConormalBoundaryPatch
