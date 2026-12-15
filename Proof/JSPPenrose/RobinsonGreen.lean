import JSPPenrose.IntrinsicBochner
import JSPPenrose.CompactScalarGreen
import JSPPenrose.WindowOutermost

/-! Interior Green formula on a manifold without boundary, with no asymptotic-flatness hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


theorem green [SigmaCompactSpace M] (data : SmoothInitialData M)
    (hn : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test) :
    Integrable (data.scalarGreenIntegrand function test) data.volume ∧
    (∫ x, data.scalarGreenIntegrand function test x ∂data.volume) = 0 := by
  classical
  let source (center : M) : Set M := (interiorSmoothCoordinateChart center).chart.source
  have hopen (center : M) : IsOpen (source center) :=
    (interiorSmoothCoordinateChart center).chart.open_source
  have hcenter (center : M) : center ∈ source center :=
    mem_interiorSmoothCoordinateChart_source (hn center)
  obtain ⟨indices, hcover⟩ := hsupport.elim_finite_subcover source hopen (by
    intro point _
    exact mem_iUnion.mpr ⟨point, hcenter point⟩)
  have hfiniteCover : tsupport test ⊆ ⋃ center : indices, source center.val := by
    intro point hpoint
    obtain ⟨center, hmem, hpoint⟩ := mem_iUnion₂.mp (hcover hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hmem⟩, hpoint⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3)
    (isClosed_tsupport test) (fun center : indices => source center.val)
      (fun center => hopen center.val) hfiniteCover
  let tests (center : indices) (point : M) := partition center point * test point
  have htests (center : indices) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (tests center) :=
    (partition center).contMDiff.mul htest
  have htestSupport (center : indices) : HasCompactSupport (tests center) :=
    hsupport.mul_left
  have htestSource (center : indices) : tsupport (tests center) ⊆ source center.val :=
    tsupport_mul_subset_left.trans (hsubordinate center)
  have hsumTests : (fun point => ∑ center, tests center point) = test := by
    funext point
    by_cases hp : point ∈ tsupport test
    · have hone : ∑ center : indices, partition center point = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hp
      simp only [tests, ← Finset.sum_mul, hone, one_mul]
    · simp only [tests, image_eq_zero_of_notMem_tsupport hp, mul_zero, Finset.sum_const_zero]
  have hlocal (center : indices) :
      (∫ x, data.scalarGreenIntegrand function (tests center) x ∂data.volume) = 0 :=
    (interiorSmoothCoordinateChart center.val).integral_scalarGreenIntegrand_eq_zero
      data (fun p _ => hn p) function (tests center)
      hfunction (htests center) (htestSupport center) (htestSource center)
  have hbulk (center : indices) : Integrable (data.scalarGreenIntegrand function (tests center)) data.volume :=
    (data.continuous_integrableOn_compact
      (data.scalarGreenIntegrand_continuous hfunction (htests center))
        (htestSupport center)).integrable_of_forall_notMem_eq_zero
        (fun point hp => data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function (tests center) hp)
  have hsumIntegrands : (fun point => ∑ center,
      data.scalarGreenIntegrand function (tests center) point) = data.scalarGreenIntegrand function test := by
    funext point
    rw [← data.scalarGreenIntegrand_sum function tests htests point, hsumTests]
  rw [← hsumIntegrands, integral_finsetSum Finset.univ (fun center _ => hbulk center)]
  exact ⟨integrable_finsetSum Finset.univ (fun center _ => hbulk center),
    Finset.sum_eq_zero fun center _ => hlocal center⟩

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
