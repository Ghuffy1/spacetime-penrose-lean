module

public import JSPPenrose.NonlinearEvansEnergy
public import EllipticPdes.Regularity.Local.WeakSolution

/-!
A larger cutoff makes an interior W12 graph admissible for the Evans
test. The nonlinear equation at that test is inherited from the
original graph because both gradients agree near its support.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

theorem cutoff_graph_eq_on
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn region cutoff)
    (function : H1amb region) {controlled : Set (EuclideanSpace ℝ (Fin dimension))}
    (hone : ∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1) :
    ∀ᵐ point ∂volume.restrict region, point ∈ controlled →
      ∀ index, cutoffMul hcutoff function index point = function index point := by
  filter_upwards [cutoffMul_zero_ae hcutoff function,
    ae_all_iff.mpr (fun index => cutoffMul_succ_ae hcutoff function index)]
    with point hzero hsuccessor hpoint index
  have hlocal : cutoff =ᶠ[𝓝 point] fun _ => (1 : ℝ) :=
    (eventually_nhdsSet_iff_forall.mp hone) point hpoint
  have hvalue : cutoff point = 1 := hlocal.self_of_nhds
  have hderivative : fderiv ℝ cutoff point = 0 := by
    rw [hlocal.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  refine Fin.cases ?_ (fun derivative => ?_) index
  · rw [hzero, hvalue, one_mul]
  · rw [hsuccessor derivative, hvalue, one_mul]
    simp only [partialD, hderivative, ContinuousLinearMap.zero_apply, zero_mul, add_zero]

theorem cutoff_graph_zero_off
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn region cutoff)
    (function : H1amb region) :
    ∀ᵐ point ∂volume.restrict region, point ∉ tsupport cutoff →
      ∀ index, cutoffMul hcutoff function index point = 0 := by
  filter_upwards [cutoffMul_zero_ae hcutoff function,
    ae_all_iff.mpr (fun index => cutoffMul_succ_ae hcutoff function index)]
    with point hzero hsuccessor hpoint index
  have hvalue : cutoff point = 0 := image_eq_zero_of_notMem_tsupport hpoint
  have hderivative : fderiv ℝ cutoff point = 0 := fderiv_of_notMem_tsupport ℝ hpoint
  refine Fin.cases ?_ (fun derivative => ?_) index
  · rw [hzero, hvalue, zero_mul]
  · rw [hsuccessor derivative, hvalue]
    simp only [partialD, hderivative, ContinuousLinearMap.zero_apply, zero_mul, add_zero]

theorem evans_test_zero_off
    {cutoff outerCutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hregion : MeasurableSet region) (hcutoff : IsTestFn region cutoff)
    (houter : IsTestFn region outerCutoff) {direction : Fin dimension} {step : ℝ}
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H01 region) :
    ∀ᵐ point ∂volume.restrict region, point ∉ tsupport outerCutoff →
      ∀ index, (evansTest hregion hcutoff houter hadmissible function : H1amb region) index point = 0 := by
  let block := diffQuotG direction (-step) hregion
    (cutoffMul (isTestFn_mul hcutoff hcutoff)
      (diffQuotG direction step hregion (function : H1amb region)))
  filter_upwards [cutoff_graph_zero_off houter block,
    ae_all_iff.mpr (fun index => Lp.coeFn_neg (cutoffMul houter block index))]
    with point hsupport hnegative hpoint index
  change (-(cutoffMul houter block index)) point = 0
  rw [hnegative index, Pi.neg_apply, hsupport hpoint index, neg_zero]

theorem localized_evans_equation
    {cutoff outerCutoff localization : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hregion : IsOpen region) (hcutoff : IsTestFn region cutoff)
    (houter : IsTestFn region outerCutoff) (hlocalization : IsTestFn region localization)
    (hone : ∀ᶠ point in 𝓝ˢ (tsupport outerCutoff), localization point = 1)
    {direction : Fin dimension} {step : ℝ}
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H1amb region) (hfunction : function ∈ W12 region)
    (originalFlux localizedFlux : Fin dimension → L2D region) (forcing : L2D region)
    (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension))
    (horiginal : ∀ᵐ point ∂volume.restrict region,
      vectorOfClasses originalFlux point = flux point
        (vectorOfClasses (fun index => function index.succ) point))
    (hlocalized : ∀ᵐ point ∂volume.restrict region,
      vectorOfClasses localizedFlux point = flux point
        (vectorOfClasses (fun index => cutoffMul hlocalization function index.succ) point))
    (hweak : ∀ test : H01 region,
      (∑ index, inner ℝ (originalFlux index) ((test : H1amb region) index.succ)) =
        inner ℝ forcing ((test : H1amb region) 0)) :
    let localized : H01 region :=
      ⟨cutoffMul hlocalization function, cutoffMul_mem_H01_of_mem_W12 hregion hlocalization hfunction⟩
    (∑ index, inner ℝ (localizedFlux index)
      ((evansTest hregion.measurableSet hcutoff houter hadmissible localized : H1amb region) index.succ)) =
      inner ℝ forcing
        ((evansTest hregion.measurableSet hcutoff houter hadmissible localized : H1amb region) 0) := by
  let localized : H01 region :=
    ⟨cutoffMul hlocalization function, cutoffMul_mem_H01_of_mem_W12 hregion hlocalization hfunction⟩
  let test := evansTest hregion.measurableSet hcutoff houter hadmissible localized
  have hfluxEqual : ∀ᵐ point ∂volume.restrict region, point ∈ tsupport outerCutoff →
      vectorOfClasses localizedFlux point = vectorOfClasses originalFlux point := by
    filter_upwards [horiginal, hlocalized, vectorOfClasses_ae (fun index => function index.succ),
      vectorOfClasses_ae (fun index => cutoffMul hlocalization function index.succ),
      cutoff_graph_eq_on hlocalization function hone] with point hfirst hsecond hraw hcut hgraph hpoint
    rw [hfirst, hsecond, hraw, hcut]
    congr 1
    ext index
    exact hgraph hpoint index.succ
  have hpair (index : Fin dimension) :
      inner ℝ (localizedFlux index) ((test : H1amb region) index.succ) =
        inner ℝ (originalFlux index) ((test : H1amb region) index.succ) := by
    rw [L2.real_inner_eq_integral, L2.real_inner_eq_integral]
    apply integral_congr_ae
    filter_upwards [hfluxEqual, vectorOfClasses_ae originalFlux, vectorOfClasses_ae localizedFlux,
      evans_test_zero_off hregion.measurableSet hcutoff houter hadmissible localized]
      with point hflux hraw hlocal hzero
    by_cases hpoint : point ∈ tsupport outerCutoff
    · have hequal := congrArg (fun vector : EuclideanSpace ℝ (Fin dimension) => vector index)
        (hflux hpoint)
      rw [hlocal, hraw] at hequal
      simp only [WithLp.ofLp_toLp] at hequal
      rw [hequal]
    · rw [hzero hpoint index.succ, mul_zero, mul_zero]
  dsimp only
  change (∑ index, inner ℝ (localizedFlux index) ((test : H1amb region) index.succ)) = _
  simp_rw [hpair]
  exact hweak test

end

end JSPPenrose.NonlinearEvans
