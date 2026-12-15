import JSPPenrose.InteriorGreen
import JSPPenrose.AmbientVectorGreenAlgebra
import JSPPenrose.MetricDivergenceProduct
import IntrinsicCutTest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Integration by parts for a smooth potential and a compact C¹ test.
The C¹ order allows the coefficient of the viscous flux in the test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose
open Bundle Set Filter Manifold MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance cutGreenMeas : MeasurableSpace M := borel M
local instance cutGreenBorel : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
theorem cut_scalar_green_continuous (data : SmoothInitialData M) {f t : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 t) :
    Continuous (data.scalarGreenIntegrand f t) := by
  have pairing : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 0
      (fun x => mvfderiv (I := 𝓡∂ 3) t x (data.gradient f x)) := fun x =>
    (ht x).mvfderiv ((data.gradient_smooth (hf x)).of_le (by simp)) (by norm_num)
  have lap : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (data.laplacian f) := fun x => data.laplacian_smoothAt (hf x)
  exact pairing.continuous.add (ht.continuous.mul lap.continuous)

namespace SmoothCoordinateChart
theorem integral_cut_scalar_green_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ chart.chart.source) :
    (∫ point, data.scalarGreenIntegrand function test point ∂data.volume) = 0 := by
  let coordinate : SpatialPoint → ℝ := ManifoldMixedGraph.zeroExtendedScalar chart test
  let coordinateIntegrand : SpatialPoint → ℝ := fun point =>
    (∑ index, partialDerivative index coordinate point *
      chart.scalarFlux data function point index) +
      coordinate point * Real.sqrt (chart.metricInCoordinates data point).det *
        coordinateLaplacian (chart.metricInCoordinates data)
          (function ∘ chart.chart.symm) point
  have hcoordinateSupport : HasCompactSupport coordinate :=
    ManifoldMixedGraph.zeroExtendedScalar_hasCompactSupport chart test hsupport hsource
  have htarget : tsupport coordinate ⊆ chart.chart.target := by
    intro point hpoint
    obtain ⟨original, horiginal, rfl⟩ :=
      ManifoldMixedGraph.zeroExtendedScalar_tsupport_subset chart test hsupport hsource hpoint
    exact chart.chart.map_source (hsource horiginal)
  have hcoordinate : ContDiff ℝ 1 coordinate := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ chart.chart.target
    · exact (chart.scalar_contDiffAt_of_contMDiffAt_one test hy (htest _)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (chart.chart.open_target.mem_nhds hy) (fun q hq =>
          ManifoldMixedGraph.zeroExtendedScalar_eq_on_target chart test hq))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (htarget h)))
  have hzeroCoordinate : (∫ point, coordinateIntegrand point) = 0 := by
    exact integral_coordinate_laplacian_test (chart.metricInCoordinates data)
      (function ∘ chart.chart.symm) coordinate (hcoordinate.of_le (by simp))
      hcoordinateSupport
      (fun point hpoint => chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (fun point hpoint => chart.scalar_contDiffAt_of_contMDiffAt_two function
        (htarget hpoint) ((hfunction _).of_le (by simp)))
      (fun point hpoint => (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos)
      (chart.metricInCoordinates_symmetric data)
  have hcoordinateZeroOutside : ∀ point, point ∉ chart.chart.target →
      coordinateIntegrand point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport coordinate := fun h => hpoint (htarget h)
    change (∑ index, partialDerivative index coordinate point *
      chart.scalarFlux data function point index) +
      coordinate point * Real.sqrt (chart.metricInCoordinates data point).det *
        coordinateLaplacian (chart.metricInCoordinates data)
          (function ∘ chart.chart.symm) point = 0
    simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ houtside,
      ContinuousLinearMap.zero_apply, zero_mul, Finset.sum_const_zero,
      image_eq_zero_of_notMem_tsupport houtside, add_zero]
  have hcoordinateIdentity (point : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
      chart.volumeDensity data point *
        data.scalarGreenIntegrand function test (chart.chart.symm point) =
      coordinateIntegrand point := by
    have htestGerm : coordinate ∘ chart.chart =ᶠ[𝓝 (chart.chart.symm point)] test := by
      filter_upwards [chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)]
        with original horiginal
      exact ManifoldMixedGraph.zeroExtendedScalar_chart_apply chart test horiginal
    have hpairing := chart.test_scalarFlux_pairing data function coordinate hpoint
      (hfunction.mdifferentiableAt (by simp))
      (hcoordinate.differentiable (by simp) point)
    rw [mvfderiv_eq_of_eventuallyEq htestGerm] at hpairing
    have hvalue : coordinate point = test (chart.chart.symm point) :=
      ManifoldMixedGraph.zeroExtendedScalar_eq_on_target chart test hpoint
    change _ =
      (∑ index, partialDerivative index coordinate point *
        chart.scalarFlux data function point index) +
      coordinate point * Real.sqrt (chart.metricInCoordinates data point).det *
        coordinateLaplacian (chart.metricInCoordinates data)
          (function ∘ chart.chart.symm) point
    rw [hpairing, hvalue,
      ← chart.laplacian_eq_coordinates_of_contMDiffAt_two data function hpoint
        ((hfunction _).of_le (by simp))]
    change Real.sqrt (chart.metricInCoordinates data point).det *
        (mvfderiv (I := 𝓡∂ 3) test (chart.chart.symm point)
            (data.gradient function (chart.chart.symm point)) +
          test (chart.chart.symm point) * data.laplacian function (chart.chart.symm point)) = _
    ring
  have hmeasurable : AEStronglyMeasurable
      (data.scalarGreenIntegrand function test ∘ chart.chart.symm)
      (chart.coordinateVolume data) :=
    chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
      ((cut_scalar_green_continuous data hfunction htest).comp_continuousOn
        chart.chart.continuousOn_symm)
  have houtside : ∀ point, point ∉ chart.chart.source →
      data.scalarGreenIntegrand function test point = 0 := by
    intro point hpoint
    exact data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function test
      (fun h => hpoint (hsource h))
  calc
    (∫ point, data.scalarGreenIntegrand function test point ∂data.volume) =
        ∫ point in chart.chart.source,
          data.scalarGreenIntegrand function test point ∂data.volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houtside).symm
    _ = ∫ point in chart.chart.source,
        (data.scalarGreenIntegrand function test ∘ chart.chart.symm)
          (chart.chart point) ∂data.volume := by
      apply setIntegral_congr_fun chart.chart.open_source.measurableSet
      intro point hpoint
      change data.scalarGreenIntegrand function test point =
        data.scalarGreenIntegrand function test (chart.chart.symm (chart.chart point))
      rw [chart.chart.left_inv hpoint]
    _ = ∫ point in chart.chart.target, chart.volumeDensity data point *
        data.scalarGreenIntegrand function test (chart.chart.symm point) :=
      chart.integral_volumeDensity data hinterior _ hmeasurable
    _ = ∫ point in chart.chart.target, coordinateIntegrand point :=
      setIntegral_congr_fun chart.chart.open_target.measurableSet hcoordinateIdentity
    _ = ∫ point, coordinateIntegrand point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hcoordinateZeroOutside
    _ = 0 := hzeroCoordinate

end SmoothCoordinateChart

open OuterAtlas

theorem integral_cut_scalar_green [SigmaCompactSpace M] (data : SmoothInitialData M)
    (hint : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (d t : M → ℝ)
    (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d) (ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 t)
    (hk : HasCompactSupport t) : (∫ x, data.scalarGreenIntegrand d t x ∂data.volume) = 0 := by
  classical
  let K := tsupport t
  let C (q : K) := interiorSmoothCoordinateChart (q : M)
  let U (q : K) := (C q).chart.source
  have subcover : K ⊆ ⋃ q : K, U q := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_interiorSmoothCoordinateChart_source (hint x)⟩
  obtain ⟨atlas,hcover⟩ := hk.elim_finite_subcover U (fun q => (C q).chart.open_source) subcover
  let I := {q : K // q ∈ atlas}
  have cover : K ⊆ ⋃ q : I, U q.val := by
    intro x hx
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem⟩
  obtain ⟨ψ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) hk.isClosed
    (fun i : I => U i.val) (fun i => (C i.val).chart.open_source) cover
  let piece (i : I) (x : M) := ψ i x * t x
  have reg (i : I) : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 (piece i) := ((ψ i).contMDiff.of_le (by simp)).mul ht
  have comp (i : I) : HasCompactSupport (piece i) :=
    hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  have each (i : I) : (∫ x, data.scalarGreenIntegrand d (piece i) x ∂data.volume) = 0 :=
    (C i.val).integral_cut_scalar_green_chart data (fun x _ => hint x) d (piece i) hd
      (reg i) (comp i) (tsupport_mul_subset_left.trans (sub i))
  have total (x : M) : (∑ i : I, piece i x) = t x := by
    dsimp only [piece]
    rw [←Finset.sum_mul]
    by_cases hx : x ∈ K
    · have h : (∑ i : I, ψ i x) = 1 := by simpa only [finsum_eq_sum_of_fintype] using ψ.sum_eq_one hx
      rw [h,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have split (x : M) : data.scalarGreenIntegrand d t x = ∑ i : I, data.scalarGreenIntegrand d (piece i) x := by
    have sumGrad : data.gradient t x = ∑ i : I, data.gradient (piece i) x := by
      have eq : (fun y => ∑ i : I, piece i y) = t := funext total
      exact eq ▸ data.gradient_finite_sum_at piece x (fun i => (reg i).mdifferentiableAt one_ne_zero)
    have pair (v : M → ℝ) := data.gradient_pairing v x (data.gradient d x)
    simp only [SmoothInitialData.scalarGreenIntegrand,←pair,Finset.sum_add_distrib,←Finset.sum_mul,
      total,sumGrad,map_sum,sum_apply]
  have integrable (i : I) : Integrable (data.scalarGreenIntegrand d (piece i)) data.volume := by
    letI : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
    apply (cut_scalar_green_continuous data hd (reg i)).integrable_of_hasCompactSupport
    apply (comp i).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra outside
    exact hx (data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport d _ outside)
  rw [show data.scalarGreenIntegrand d t = fun x => ∑ i : I, data.scalarGreenIntegrand d (piece i) x from funext split,
    integral_finsetSum _ (fun i _ => integrable i)]
  exact Finset.sum_eq_zero (fun i _ => each i)

theorem integral_cut_weighted_gradient [SigmaCompactSpace M] (data : SmoothInitialData M)
    (hint : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (d a t : M → ℝ)
    (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d) (ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 t)
    (hk : HasCompactSupport t) (ha : ∀ x ∈ tsupport t, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 a x) :
    (∫ x, a x * mvfderiv (I := 𝓡∂ 3) t x (data.gradient d x) +
      t x * data.vectorDivergence (a • data.gradient d) x ∂data.volume) = 0 := by
  let test : M → ℝ := a * t
  have vanish {x : M} (hx : x ∉ tsupport t) : test =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change a y * t y = 0
    simp only [hy,Pi.zero_apply,mul_zero]
  have reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 test := by
    intro x
    by_cases hx : x ∈ tsupport t
    · exact (ha x hx).mul (ht x)
    · exact contMDiffAt_const.congr_of_eventuallyEq (vanish hx)
  rw [←integral_cut_scalar_green data hint d test hd reg
    (hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change a x * mvfderiv (I := 𝓡∂ 3) t x (data.gradient d x) +
    t x * data.vectorDivergence (a • data.gradient d) x = data.scalarGreenIntegrand d test x
  by_cases hx : x ∈ tsupport t
  · have da := (ha x hx).mdifferentiableAt one_ne_zero
    have dt := (ht x).mdifferentiableAt one_ne_zero
    rw [data.vectorDivergence_smul da ((data.gradient_smooth (hd x)).mdifferentiableAt (by simp)),
      data.vectorDivergence_gradient]
    unfold SmoothInitialData.scalarGreenIntegrand
    change _ = mvfderiv (I := 𝓡∂ 3) (fun y => a y * t y) x (data.gradient d x) + a x*t x*data.laplacian d x
    rw [mvfderiv_fun_mul da dt]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hx, mvfderiv_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx),
      data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport d test (fun h => hx (tsupport_mul_subset_right h))]
    simp only [mvfderiv_zero,zero_apply,mul_zero,zero_mul,add_zero]

end JSPPenrose
#print axioms JSPPenrose.SmoothCoordinateChart.integral_cut_scalar_green_chart
#print axioms JSPPenrose.integral_cut_scalar_green
#print axioms JSPPenrose.integral_cut_weighted_gradient
