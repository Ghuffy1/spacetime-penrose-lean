module

public import JSPPenrose.IntrinsicDirichletCoordinates
public import JSPPenrose.IntrinsicDirichletOddGradient
public import EllipticPdes.Extension.HalfSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Smooth tests that vanish on the flat face give genuine H01 elements on
the upper half-ball. Slab cutoffs give compactly supported interior tests.
The flat-zero condition bounds the cutoff derivative term, and dominated
L2 convergence proves convergence of every coordinate of the test graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

private theorem tendsto_L2_of_uniform_bound
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (sequence : ℕ → Lp ℝ 2 measure) (target : Lp ℝ 2 measure)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hsequence : ∀ index, ∀ᵐ point ∂measure, |sequence index point| ≤ bound)
    (htarget : ∀ᵐ point ∂measure, |target point| ≤ bound)
    (hpointwise : ∀ᵐ point ∂measure,
      Tendsto (fun index => sequence index point) atTop (𝓝 (target point))) :
    Tendsto sequence atTop (𝓝 target) := by
  have hintegral : Tendsto
      (fun index => ∫ point, (sequence index point - target point) ^ 2 ∂measure)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun (index : ℕ) (point : X) => (sequence index point - target point) ^ 2)
      (f := fun _ : X => (0 : ℝ)) (fun _ : X => (2 * bound) ^ 2)
      (fun index => ((Lp.memLp (sequence index)).aestronglyMeasurable.sub
        (Lp.memLp target).aestronglyMeasurable).pow 2) (integrable_const _)
      (fun index => by
        filter_upwards [hsequence index, htarget] with point hfirst hsecond
        have hdiff : |sequence index point - target point| ≤ 2 * bound :=
          (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans_eq (two_mul bound).symm)
        have hsquare := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hbound)).mpr hdiff
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (sequence index point - target point)), sq_abs] using hsquare)
      (hpointwise.mono fun point hpoint => by
        have hconstant : Tendsto (fun _ : ℕ => target point) atTop (𝓝 (target point)) :=
          tendsto_const_nhds
        simpa only [sub_self, zero_pow two_ne_zero] using
          (hpoint.sub hconstant).pow 2)
    simpa only [integral_zero] using h
  have hidentity (index : ℕ) : ‖sequence index - target‖ ^ 2 =
      ∫ point, (sequence index point - target point) ^ 2 ∂measure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (sequence index) target] with point hpoint
    rw [Real.inner_apply, hpoint, Pi.sub_apply]
    ring
  have hnormSquare : Tendsto (fun index => ‖sequence index - target‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hidentity] using hintegral
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnormSquare
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem flatZero_restricted_testGraph_mem_H01
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (hball : tsupport test ⊆ ball base radius)
    (hzero : ∀ point, point normal = 0 → test point = 0) :
    let region := ball base radius ∩ {point : SpatialPoint | 0 < point normal}
    let wholeTest : IsTestFn (univ : Set SpatialPoint) test := ⟨htest, hsupport, subset_univ _⟩
    restrictAmbientH1 region wholeTest.testGraph ∈ H01 region := by
  classical
  let region := ball base radius ∩ {point : SpatialPoint | 0 < point normal}
  let measure := volume.restrict region
  let wholeTest : IsTestFn (univ : Set SpatialPoint) test := ⟨htest, hsupport, subset_univ _⟩
  let cutoff := fun index : ℕ => EllipticPdes.Extension.slabCut
    (EuclideanSpace.proj normal) (1 / ((index : ℝ) + 1))
  let approximation := fun index point => cutoff index point * test point
  have hopen : IsOpen region := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hregion : MeasurableSet region := hopen.measurableSet
  letI : IsFiniteMeasure measure :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (show region ⊆ closedBall base radius from
        fun _ hpoint => ball_subset_closedBall hpoint.1)).trans_lt
          (isCompact_closedBall base radius).measure_lt_top⟩
  have hcutoffSmooth (index : ℕ) : ContDiff ℝ ∞ (cutoff index) :=
    EllipticPdes.Extension.contDiff_slabCut _ _
  have happroxSmooth (index : ℕ) : ContDiff ℝ ∞ (approximation index) :=
    (hcutoffSmooth index).mul htest
  have happroxSupport (index : ℕ) : HasCompactSupport (approximation index) := hsupport.mul_left
  have happroxTest (index : ℕ) : IsTestFn region (approximation index) := by
    refine ⟨happroxSmooth index, happroxSupport index, ?_⟩
    intro point hpoint
    refine ⟨hball (tsupport_mul_subset_right hpoint), ?_⟩
    exact EllipticPdes.Extension.tsupport_mul_slabCut_subset (by positivity) test hpoint
  let approximant := fun index => (happroxTest index).testGraph
  let target := restrictAmbientH1 region wholeTest.testGraph
  obtain ⟨valueBound, hvalueBound, hvalue, hpartial⟩ :=
    EllipticPdes.Extension.exists_bound_with_partials htest hsupport
  obtain ⟨gradientBound, hgradient⟩ := (hsupport.fderiv ℝ).exists_bound_of_continuous
    (htest.continuous_fderiv (by simp))
  have hgradientBound : 0 ≤ gradientBound := (norm_nonneg _).trans (hgradient 0)
  obtain ⟨cutoffBound, hcutoffBound, hcutoffDerivative⟩ :=
    EllipticPdes.Extension.exists_bound_deriv_smoothTransition
  let bound := valueBound + 2 * cutoffBound * gradientBound
  have hbound : 0 ≤ bound := add_nonneg hvalueBound
    (mul_nonneg (mul_nonneg (by norm_num) hcutoffBound) hgradientBound)
  have hvalueBound' : valueBound ≤ bound := by
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hcutoffBound) hgradientBound)
  have hcutoffNorm (index : ℕ) (point : SpatialPoint) : |cutoff index point| ≤ 1 :=
    EllipticPdes.Extension.norm_slabCut_le_one _ _ _
  have hcutoffTerm (index : ℕ) (direction : SpatialIndex) (point : SpatialPoint) :
      |partialD direction (cutoff index) point * test point| ≤ 2 * cutoffBound * gradientBound := by
    let width := 1 / ((index : ℝ) + 1)
    have hwidth : 0 < width := by dsimp only [width]; positivity
    by_cases hslab : point normal ∈ Icc width (2 * width)
    · have hpositive : 0 < point normal := hwidth.trans_le hslab.1
      have hderiv : |partialD direction (cutoff index) point| ≤ cutoffBound / width := by
        have h := EllipticPdes.Extension.abs_fderiv_slabCut_le
          (ℓ := EuclideanSpace.proj normal) hwidth hcutoffDerivative point
          (EuclideanSpace.single direction 1)
        change |partialD direction (cutoff index) point| ≤
          cutoffBound / width * |(EuclideanSpace.single direction (1 : ℝ)) normal| at h
        have hcoordinate : |(EuclideanSpace.single direction (1 : ℝ)) normal| ≤ 1 := by
          by_cases hequal : normal = direction <;> simp [PiLp.single_apply, hequal]
        exact h.trans ((mul_le_mul_of_nonneg_left hcoordinate
          (div_nonneg hcutoffBound hwidth.le)).trans_eq (mul_one _))
      have htestValue : |test point| ≤ gradientBound * (2 * width) := by
        have h := EllipticPdes.Extension.abs_le_of_vanishes_on_hyperplane
          (htest.differentiable (by simp)) hgradient
          (ℓ := EuclideanSpace.proj normal) (v := EuclideanSpace.single normal (1 : ℝ))
          (by simp) hzero point
        have hnorm : ‖(EuclideanSpace.single normal (1 : ℝ) : SpatialPoint)‖ = 1 := by simp
        rw [hnorm, mul_one] at h
        change |test point| ≤ gradientBound * |point normal| at h
        rw [abs_of_pos hpositive] at h
        exact h.trans (mul_le_mul_of_nonneg_left hslab.2 hgradientBound)
      rw [abs_mul]
      exact (mul_le_mul hderiv htestValue (abs_nonneg _)
        (div_nonneg hcutoffBound hwidth.le)).trans_eq (by field_simp [hwidth.ne'])
    · have hzeroDerivative : partialD direction (cutoff index) point = 0 :=
        EllipticPdes.Extension.fderiv_slabCut_eq_zero_of_notMem hwidth hslab _
      rw [hzeroDerivative, zero_mul, abs_zero]
      positivity
  have hpartialFormula (index : ℕ) (direction : SpatialIndex) (point : SpatialPoint) :
      partialD direction (approximation index) point =
        partialD direction (cutoff index) point * test point +
          cutoff index point * partialD direction test point := by
    change fderiv ℝ (cutoff index * test) point (EuclideanSpace.single direction 1) = _
    rw [fderiv_mul ((hcutoffSmooth index).differentiable (by simp) point)
      (htest.differentiable (by simp) point)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    unfold partialD
    ring
  have hvalueApprox (index : ℕ) (point : SpatialPoint) : |approximation index point| ≤ bound := by
    change |cutoff index point * test point| ≤ bound
    rw [abs_mul]
    exact ((mul_le_mul (hcutoffNorm index point) (hvalue point) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)).trans hvalueBound'
  have hpartialApprox (index : ℕ) (direction : SpatialIndex) (point : SpatialPoint) :
      |partialD direction (approximation index) point| ≤ bound := by
    rw [hpartialFormula]
    have hsecond : |cutoff index point * partialD direction test point| ≤ valueBound := by
      rw [abs_mul]
      exact (mul_le_mul (hcutoffNorm index point) (hpartial direction point)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans ((add_le_add (hcutoffTerm index direction point) hsecond).trans_eq (add_comm _ _))
  have heventual (point : SpatialPoint) (hpoint : point ∈ region) :
      ∀ᶠ index in atTop, approximation index =ᶠ[𝓝 point] test := by
    have hpositive : 0 < point normal := hpoint.2
    have hsmall := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < point normal / 4))
    filter_upwards [hsmall] with index hindex
    have hneighborhood : ∀ᶠ other in 𝓝 point, point normal / 2 < other normal :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous).mem_nhds
        (by change point normal / 2 < point normal; linarith)
    filter_upwards [hneighborhood] with other hother
    have hone : cutoff index other = 1 := by
      apply EllipticPdes.Extension.slabCut_eq_one (by positivity)
      change 2 * (1 / ((index : ℝ) + 1)) ≤ other normal
      change point normal / 2 < other normal at hother
      linarith
    change cutoff index other * test other = test other
    rw [hone, one_mul]
  have hwholeValue : (wholeTest.testGraph 0 : SpatialPoint → ℝ) =ᵐ[volume] test := by
    rw [IsTestFn.testGraph_zero]
    simpa only [Measure.restrict_univ] using wholeTest.coeFn_testCls
  have hwholePartial (direction : SpatialIndex) :
      (wholeTest.testGraph direction.succ : SpatialPoint → ℝ) =ᵐ[volume] partialD direction test := by
    rw [IsTestFn.testGraph_succ]
    simpa only [Measure.restrict_univ] using wholeTest.coeFn_partialCls direction
  have hrepresentative (index : Fin 4) : (target index : SpatialPoint → ℝ) =ᵐ[measure]
      (Fin.cases test (fun direction => partialD direction test) index) := by
    refine Fin.cases ?_ (fun direction => ?_) index
    · simp only [Fin.cases_zero]
      change (restrictAmbientH1 region wholeTest.testGraph 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] test
      exact Filter.EventuallyEq.trans
        (restrictAmbientH1_ae region hregion wholeTest.testGraph 0)
        (ae_restrict_of_ae hwholeValue)
    · simp only [Fin.cases_succ]
      change (restrictAmbientH1 region wholeTest.testGraph direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] partialD direction test
      exact Filter.EventuallyEq.trans
        (restrictAmbientH1_ae region hregion wholeTest.testGraph direction.succ)
        (ae_restrict_of_ae (hwholePartial direction))
  have happroxRepresentative (number : ℕ) (index : Fin 4) :
      (approximant number index : SpatialPoint → ℝ) =ᵐ[measure]
        Fin.cases (approximation number) (fun direction => partialD direction (approximation number)) index := by
    refine Fin.cases ?_ (fun direction => ?_) index
    · simp only [Fin.cases_zero]
      change ((happroxTest number).testGraph 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] approximation number
      rw [IsTestFn.testGraph_zero]
      exact (happroxTest number).coeFn_testCls
    · simp only [Fin.cases_succ]
      change ((happroxTest number).testGraph direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] partialD direction (approximation number)
      rw [IsTestFn.testGraph_succ]
      exact (happroxTest number).coeFn_partialCls direction
  have hcomponent (index : Fin 4) :
      Tendsto (fun number => approximant number index) atTop (𝓝 (target index)) := by
    apply tendsto_L2_of_uniform_bound _ _ bound hbound
    · intro number
      filter_upwards [happroxRepresentative number index] with point hpoint
      rw [hpoint]
      exact Fin.cases (hvalueApprox number point) (fun direction => hpartialApprox number direction point) index
    · filter_upwards [hrepresentative index] with point hpoint
      rw [hpoint]
      exact Fin.cases ((hvalue point).trans hvalueBound')
        (fun direction => (hpartial direction point).trans hvalueBound') index
    · filter_upwards [ae_all_iff.mpr (fun number => happroxRepresentative number index),
        hrepresentative index, ae_restrict_mem hregion] with point happrox htarget hpoint
      have hjet : ∀ᶠ number in atTop,
          Fin.cases (motive := fun _ : Fin 4 => SpatialPoint → ℝ)
            (approximation number) (fun direction => partialD direction (approximation number)) index point =
            Fin.cases (motive := fun _ : Fin 4 => SpatialPoint → ℝ)
              test (fun direction => partialD direction test) index point := by
        filter_upwards [heventual point hpoint] with number hnumber
        rcases Fin.eq_zero_or_eq_succ index with hzeroIndex | ⟨direction, hsuccessor⟩
        · subst index
          simpa only [Fin.cases_zero] using hnumber.eq_of_nhds
        · subst index
          simp only [Fin.cases_succ]
          change partialD direction (approximation number) point = partialD direction test point
          exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
            derivative (EuclideanSpace.single direction 1)) hnumber.fderiv_eq
      have hconstant : Tendsto (fun _ : ℕ => (target index : SpatialPoint → ℝ) point)
          atTop (𝓝 ((target index : SpatialPoint → ℝ) point)) := tendsto_const_nhds
      apply hconstant.congr'
      filter_upwards [hjet] with number hnumber
      exact (((happrox number).trans hnumber).trans htarget.symm).symm
  have hconvergence : Tendsto approximant atTop (𝓝 target) := by
    have hpi := tendsto_pi_nhds.mpr hcomponent
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => L2D region)).continuousAt.tendsto.comp hpi
  have hclosed : IsClosed (H01 region : Set (H1amb region)) := Submodule.isClosed_topologicalClosure _
  exact hclosed.mem_of_tendsto hconvergence (Eventually.of_forall fun number => testGraph_mem_H01 (happroxTest number))

theorem restrictAmbientH1_smooth_value_ae
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    {test : SpatialPoint → ℝ} (htest : IsTestFn (univ : Set SpatialPoint) test) :
    (restrictAmbientH1 region htest.testGraph 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] test := by
  have hvalue : (htest.testGraph 0 : SpatialPoint → ℝ) =ᵐ[volume] test := by
    rw [IsTestFn.testGraph_zero]
    simpa only [Measure.restrict_univ] using htest.coeFn_testCls
  exact Filter.EventuallyEq.trans (restrictAmbientH1_ae region hregion htest.testGraph 0)
    (ae_restrict_of_ae hvalue)

theorem restrictAmbientH1_smooth_partial_ae
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    {test : SpatialPoint → ℝ} (htest : IsTestFn (univ : Set SpatialPoint) test)
    (direction : SpatialIndex) :
    (restrictAmbientH1 region htest.testGraph direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] partialD direction test := by
  have hpartial : (htest.testGraph direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume] partialD direction test := by
    rw [IsTestFn.testGraph_succ]
    simpa only [Measure.restrict_univ] using htest.coeFn_partialCls direction
  exact Filter.EventuallyEq.trans
    (restrictAmbientH1_ae region hregion htest.testGraph direction.succ)
    (ae_restrict_of_ae hpartial)

theorem reflectedDifference_mem_H01
    (normal : SpatialIndex) (radius : ℝ)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball (0 : SpatialPoint) radius) test) :
    let difference := oddScalar normal test
    let wholeTest : IsTestFn (univ : Set SpatialPoint) difference :=
      ⟨htest.1.sub (EllipticPdes.Extension.contDiff_comp_reflect htest.1 normal),
        htest.2.1.sub (EllipticPdes.Extension.hasCompactSupport_comp_reflect htest.2.1 normal),
        subset_univ _⟩
    restrictAmbientH1 (ball (0 : SpatialPoint) radius ∩ {point : SpatialPoint | 0 < point normal})
      wholeTest.testGraph ∈
        H01 (ball (0 : SpatialPoint) radius ∩ {point : SpatialPoint | 0 < point normal}) := by
  classical
  have hreflectedMem (point : SpatialPoint) :
      point ∈ tsupport (fun point => test (EllipticPdes.Extension.reflectLI normal point)) ↔
        EllipticPdes.Extension.reflectLI normal point ∈ tsupport test := by
    have hequal := EllipticPdes.Embedding.tsupport_comp_homeomorph
      (EllipticPdes.Extension.reflectLI normal).toHomeomorph test
    change tsupport (fun point => test (EllipticPdes.Extension.reflectLI normal point)) =
      (EllipticPdes.Extension.reflectLI normal) ⁻¹' tsupport test at hequal
    exact Set.ext_iff.mp hequal point
  have hreflectedSupport : tsupport (fun point => test (EllipticPdes.Extension.reflectLI normal point)) ⊆
      ball (0 : SpatialPoint) radius := by
    intro point hpoint
    have hpreimage : EllipticPdes.Extension.reflectLI normal point ∈ tsupport test :=
      (hreflectedMem point).mp hpoint
    have hball := htest.2.2 hpreimage
    simpa only [mem_ball, dist_zero_right,
      (EllipticPdes.Extension.reflectLI normal).norm_map] using hball
  have hdifferenceSupport : tsupport (oddScalar normal test) ⊆ ball (0 : SpatialPoint) radius := by
    have hsupport : Function.support (oddScalar normal test) ⊆
        tsupport test ∪ tsupport (fun point => test (EllipticPdes.Extension.reflectLI normal point)) := by
      intro point hpoint
      by_cases hfirst : point ∈ tsupport test
      · exact Or.inl hfirst
      · right
        by_contra hsecond
        have hfirstValue : test point = 0 := image_eq_zero_of_notMem_tsupport hfirst
        have hsecondValue : test (EllipticPdes.Extension.reflectLI normal point) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hsecond ((hreflectedMem point).mpr h))
        exact hpoint (by simp only [oddScalar, hfirstValue, hsecondValue, sub_self])
    exact (closure_minimal hsupport
      ((isClosed_tsupport test).union
        (isClosed_tsupport (fun point => test (EllipticPdes.Extension.reflectLI normal point))))).trans
      (union_subset htest.2.2 hreflectedSupport)
  apply flatZero_restricted_testGraph_mem_H01 normal (0 : SpatialPoint) radius
    (oddScalar normal test)
    (htest.1.sub (EllipticPdes.Extension.contDiff_comp_reflect htest.1 normal))
    (htest.2.1.sub (EllipticPdes.Extension.hasCompactSupport_comp_reflect htest.2.1 normal))
    hdifferenceSupport
  intro point hpoint
  exact oddScalar_face normal test hpoint

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
