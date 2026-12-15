import JSPPenrose.SurfaceGreenFormula

/-!
The full Green identity for the actual induced metric on a compact
surface, including symmetry and the sign of its scalar Laplacian.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance stabilityGreenIdentityInstance0 : MeasurableSpace M := borel M
local instance stabilityGreenIdentityInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityGreenIdentityInstance2 : MeasurableSpace S := borel S
local instance stabilityGreenIdentityInstance3 : BorelSpace S := ⟨rfl⟩

omit [T2Space M] in
theorem surfaceGreenIntegrand_sum (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (tests : index → S → ℝ)
    (htests : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (tests i))
    (function : S → ℝ) (point : S) :
    surface.surfaceGreenIntegrand data function (fun other => ∑ i, tests i other) point =
      ∑ i, surface.surfaceGreenIntegrand data function (tests i) point := by
  classical
  simp only [surfaceGreenIntegrand]
  rw [surface_mvfderiv_finset_sum Finset.univ tests point (fun i _ => htests i)]
  simp only [sum_apply, Finset.sum_add_distrib, Finset.sum_mul]

theorem integral_surfaceGreenIntegrand_eq_zero [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function test : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    (∫ point, surface.surfaceGreenIntegrand data function test point
      ∂surface.inducedAreaMeasure data) = 0 := by
  classical
  obtain ⟨indices, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun center : S => (extChartAt (𝓡 2) center).source)
    (fun center => isOpen_extChartAt_source center) (by
      intro point _
      exact mem_iUnion.mpr ⟨point, mem_extChartAt_source point⟩)
  have hfiniteCover : (univ : Set S) ⊆ ⋃ center : indices, (extChartAt (𝓡 2) center.val).source := by
    intro point hpoint
    obtain ⟨center, hcenter, hsource⟩ := mem_iUnion₂.mp (hcover hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hcenter⟩, hsource⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 2) isClosed_univ (fun center : indices => (extChartAt (𝓡 2) center.val).source)
    (fun center => isOpen_extChartAt_source center.val) hfiniteCover
  have hsum (point : S) : ∑ center, partition center point = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one (mem_univ point)
  let tests : indices → S → ℝ := fun center point => partition center point * test point
  have htests (center : indices) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (tests center) :=
    (partition center).contMDiff.mul htest
  have hsumTests : (fun point => ∑ center, tests center point) = test := by
    funext point
    simp only [tests, ← Finset.sum_mul, hsum point, one_mul]
  have hsumIntegrands :
      (fun point => ∑ center, surface.surfaceGreenIntegrand data function (tests center) point) =
        surface.surfaceGreenIntegrand data function test := by
    funext point
    rw [← surface.surfaceGreenIntegrand_sum data tests htests function point, hsumTests]
  calc
    _ = ∫ point, ∑ center, surface.surfaceGreenIntegrand data function (tests center) point
        ∂surface.inducedAreaMeasure data := by rw [hsumIntegrands]
    _ = ∑ center, ∫ point, surface.surfaceGreenIntegrand data function (tests center) point
        ∂surface.inducedAreaMeasure data :=
      integral_finsetSum Finset.univ
        (fun center _ => surface.surfaceGreenIntegrand_integrable data hfunction (htests center))
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro center _
      apply surface.integral_surfaceGreenIntegrand_of_support_in_chart data center.val function
        (tests center) hfunction (htests center)
        (isClosed_tsupport (tests center)).isCompact
      change tsupport ((partition center : S → ℝ) * test) ⊆ _
      exact tsupport_mul_subset_left.trans (hsubordinate center)

omit [T2Space M] [T2Space S] in
theorem surface_gradient_pairing_continuous (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {first second : S → ℝ}
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second) :
    Continuous (fun point => surface.inducedMetric data point
      (surface.surfaceGradient data first point) (surface.surfaceGradient data second point)) := by
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun point => surface.inducedMetric data point
      (surface.surfaceGradient data first point) (surface.surfaceGradient data second point)) := by
    intro point
    exact surface.contMDiffAt_inducedMetric_apply data
      (surface.surfaceGradient_smoothAt data (hfirst.contMDiffAt (x := point)))
      (surface.surfaceGradient_smoothAt data (hsecond.contMDiffAt (x := point)))
  exact hsmooth.continuous

theorem integral_surface_gradient_pairing [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function test : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    (∫ point, surface.inducedMetric data point (surface.surfaceGradient data test point)
        (surface.surfaceGradient data function point) ∂surface.inducedAreaMeasure data) =
      -(∫ point, test point * surface.surfaceLaplacian data function point
        ∂surface.inducedAreaMeasure data) := by
  have hpairing := surface.continuous_integrable_inducedArea data
    (surface.surface_gradient_pairing_continuous data htest hfunction)
  have hlaplacian : Continuous (surface.surfaceLaplacian data function) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data function) from
      fun point => surface.surfaceLaplacian_smoothAt data (hfunction.contMDiffAt (x := point))).continuous
  have hproduct : Integrable
      (fun point => test point * surface.surfaceLaplacian data function point)
      (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data (htest.continuous.mul hlaplacian)
  have hintegrand : surface.surfaceGreenIntegrand data function test =
      (fun point => surface.inducedMetric data point (surface.surfaceGradient data test point)
        (surface.surfaceGradient data function point) +
          test point * surface.surfaceLaplacian data function point) := by
    funext point
    simp only [surfaceGreenIntegrand, surface.surfaceGradient_pairing]
  have hzero := surface.integral_surfaceGreenIntegrand_eq_zero data function test hfunction htest
  rw [hintegrand, integral_add hpairing hproduct] at hzero
  linarith

theorem integral_surfaceLaplacian_symmetric [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : S → ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second) :
    (∫ point, first point * surface.surfaceLaplacian data second point
      ∂surface.inducedAreaMeasure data) =
    ∫ point, second point * surface.surfaceLaplacian data first point
      ∂surface.inducedAreaMeasure data := by
  have hforward := surface.integral_surface_gradient_pairing data second first hsecond hfirst
  have hreverse := surface.integral_surface_gradient_pairing data first second hfirst hsecond
  have hpairing :
      (∫ point, surface.inducedMetric data point (surface.surfaceGradient data first point)
        (surface.surfaceGradient data second point) ∂surface.inducedAreaMeasure data) =
      ∫ point, surface.inducedMetric data point (surface.surfaceGradient data second point)
        (surface.surfaceGradient data first point) ∂surface.inducedAreaMeasure data := by
    apply integral_congr_ae
    exact Eventually.of_forall fun point => surface.inducedMetric_symmetric data point _ _
  linarith

theorem integral_mul_surfaceLaplacian_nonpos [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) :
    (∫ point, function point * surface.surfaceLaplacian data function point
      ∂surface.inducedAreaMeasure data) ≤ 0 := by
  have henergy : 0 ≤ ∫ point, surface.inducedMetric data point
      (surface.surfaceGradient data function point) (surface.surfaceGradient data function point)
        ∂surface.inducedAreaMeasure data :=
    integral_nonneg fun point => surface.surfaceGradient_energy_nonneg data function point
  have hgreen := surface.integral_surface_gradient_pairing data function function hfunction hfunction
  linarith

end

end JSPPenrose.EmbeddedSurface
