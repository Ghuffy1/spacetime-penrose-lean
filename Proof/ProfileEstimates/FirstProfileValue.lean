module

public import ProfileEstimates.CanonicalEndHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Bundle Elliptic Filter Set Matrix CoupledWarp
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- At a critical point the canonical trace consists of the background trace
and a positive multiple of the metric trace of the first profile's Hessian. -/
theorem traceValue_at_critical_jet (g K : CovariantTensor) (scale : ℝ) (hs : 0 < scale)
    (j : Input) (hd : j.2.2.1 = 0) :
    traceValue g K scale hs j = tensorTrace g K + fluxWeight g scale hs j * tensorTrace g j.2.2.2 := by
  simp only [traceValue, gradient, hd, Matrix.mulVec_zero, tensorPairing, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_zero, sumTensor, tensorTrace, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Maximum-principle estimate in a chart for either sign of the canonical
first equation. Only the trace of the prepared tensor at the extremum enters. -/
theorem signed_capillarity_le_at_max (g : TensorField) (K : CovariantTensor) (f : SpatialPoint → ℝ)
    (x : SpatialPoint) (j : Input) (scale τ s : ℝ) (hs : 0 < scale) (hsign : s ^ 2 = 1)
    (hg : ((g x)⁻¹).PosDef) (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax (fun z => s * f z) x)
    (hd : ∀ i, j.2.2.1 i = fderiv ℝ f x (spatialDirection i))
    (hH : j.2.2.2 = coordinateHessian g f x)
    (heq : traceValue (g x)⁻¹ K scale hs j = τ * f x) :
    τ * (s * f x) ≤ |tensorTrace (g x)⁻¹ K| := by
  have hnonzero : s ≠ 0 := by rintro rfl; norm_num at hsign
  have hder := hmax.fderiv_eq_zero
  rw [fderiv_const_mul (hf.differentiableAt (by simp)) s] at hder
  have hj : j.2.2.1 = 0 := by
    funext i
    have hv := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection i)) hder
    simp only [_root_.smul_apply, smul_eq_mul, _root_.zero_apply] at hv
    exact (hd i).trans ((mul_eq_zero.mp hv).resolve_left hnonzero)
  let S : TensorField := fun y => (g y)⁻¹
  let A := fun y => matrixCLM (S y)
  let b := connectionDrift g S
  let c := fun _ : SpatialPoint => (0 : ℝ)
  have hpos (v : SpatialPoint) : 0 ≤ ⟪A x v, v⟫ := by
    rw [real_inner_comm, show A x = matrixCLM (S x) from rfl, matrixCLM, Matrix.inner_toEuclideanCLM]
    exact hg.posSemidef.dotProduct_mulVec_nonneg _
  have hn := le_nondivOperator_of_isLocalMax (A := A) (b := b) (c := c)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hg.isHermitian) hpos
    (contDiffAt_const.mul hf) hmax
  have hlin := nondivOperator_add_smul A b c (contDiffAt_const (c := (0 : ℝ))) hf s
  simp only [zero_add, nondivOperator_const, mul_zero] at hlin
  rw [hlin, end_operator_eq_contraction g S c f x hf] at hn
  change 0 * _ ≤ s * (-tensorTrace (g x)⁻¹ (coordinateHessian g f x) + 0 * f x) at hn
  simp only [zero_mul, add_zero, mul_neg, neg_nonneg] at hn
  rw [traceValue_at_critical_jet _ _ _ _ _ hj, hH] at heq
  have hw : 0 < fluxWeight (g x)⁻¹ scale hs j :=
    div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (denominator_pos _ _ _ _))
  have htrace : s * tensorTrace (g x)⁻¹ K ≤ |tensorTrace (g x)⁻¹ K| := by
    rcases sq_eq_one_iff.mp hsign with h | h
    · simpa only [h, one_mul] using le_abs_self (tensorTrace (g x)⁻¹ K)
    · simpa only [h, neg_one_mul, abs_neg] using le_abs_self (-(tensorTrace (g x)⁻¹ K))
  have hsigned := congrArg (fun z : ℝ => s * z) heq
  nlinarith only [htrace, hsigned, mul_nonpos_of_nonneg_of_nonpos hw.le hn]

/-- Local realization of the first trace equation on the interior charts
of a compact Dirichlet domain. The scalar trace bound uses a fixed
background function times a homotopy factor of absolute value at most one. -/
def HasFirstTraceCharts {M : Type*} [TopologicalSpace M] (D : Set M) (f T : M → ℝ)
    (scale τ : ℝ) (hs : 0 < scale) : Prop :=
  ∀ p ∈ D, f p = 0 ∨ p ∈ interior D ∧
    ∃ (chart : OpenPartialHomeomorph M SpatialPoint) (_ : p ∈ chart.source)
      (g : TensorField) (K : CovariantTensor) (j : Input) (a : ℝ),
      let x := chart p
      let v := f ∘ chart.symm
      ((g x)⁻¹).PosDef ∧ ContDiffAt ℝ 2 v x ∧
      (∀ i, j.2.2.1 i = fderiv ℝ v x (spatialDirection i)) ∧ j.2.2.2 = coordinateHessian g v x ∧
      traceValue (g x)⁻¹ K scale hs j = τ * v x ∧ tensorTrace (g x)⁻¹ K = a * T p ∧ |a| ≤ 1

/-- The compact maximum principle with an explicit bound on the background trace. -/
theorem first_profile_value_bound_of_trace_charts {M : Type*} [TopologicalSpace M]
    (T : M → ℝ) (C scale τ : ℝ) (hC : 0 ≤ C) (hs : 0 < scale) (hτ : 0 < τ)
    (D : Set M) (hD : IsCompact D) (f : M → ℝ) (hf : ContinuousOn f D)
    (hcharts : HasFirstTraceCharts D f T scale τ hs) (hbound : ∀ p ∈ D, |T p| ≤ C)
    (x : M) (hx : x ∈ D) : |f x| ≤ C / τ := by
  have signed (s : ℝ) (hsign : s ^ 2 = 1) : s * f x ≤ C / τ := by
    obtain ⟨p, hp, hmax⟩ := hD.exists_isMaxOn ⟨x, hx⟩ (continuousOn_const.mul hf : ContinuousOn (fun z => s * f z) D)
    change IsMaxOn (fun z => s * f z) D p at hmax
    apply (isMaxOn_iff.mp hmax x hx).trans
    rcases hcharts p hp with hz | ⟨hint, chart, hsrc, g, K, j, a, hg, hf₂, hd, hH, heq, htrace, ha⟩
    · simpa only [hz, mul_zero] using div_nonneg hC hτ.le
    have htarget := chart.map_source hsrc
    have hnear : ∀ᶠ z in 𝓝 (chart p), chart.symm z ∈ D := by
      apply (chart.continuousAt_symm htarget).tendsto
      simpa only [chart.left_inv hsrc] using mem_interior_iff_mem_nhds.mp hint
    have hmax' : IsLocalMax (fun z => s * (f ∘ chart.symm) z) (chart p) := by
      filter_upwards [hnear] with z hz
      simpa only [Function.comp_apply, chart.left_inv hsrc] using isMaxOn_iff.mp hmax (chart.symm z) hz
    have hle := signed_capillarity_le_at_max g K (f ∘ chart.symm) (chart p) j scale τ s hs
      hsign hg hf₂ hmax' hd hH heq
    simp only [Function.comp_apply, chart.left_inv hsrc, htrace, abs_mul] at hle
    apply (le_div_iff₀ hτ).mpr
    rw [mul_comm]
    exact hle.trans ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa only [one_mul] using hbound p hp))
  exact abs_le.mpr ⟨by linarith only [signed (-1) (by norm_num)], by simpa only [one_mul] using signed 1 (by norm_num)⟩

/-- A bound chosen before the truncation, coefficients, homotopy factor,
lapse scale and solution. The capillarity dependence is explicit. -/
theorem exists_uniform_first_profile_value_bound {M : Type*} [TopologicalSpace M]
    (T : M → ℝ) (hT : Continuous T) (hcompactT : HasCompactSupport T) :
    ∃ C ≥ (0 : ℝ), ∀ (scale τ : ℝ) (hs : 0 < scale), 0 < τ →
    ∀ (D : Set M), IsCompact D → ∀ (f : M → ℝ), ContinuousOn f D →
    HasFirstTraceCharts D f T scale τ hs → ∀ x ∈ D, |f x| ≤ C / τ := by
  obtain ⟨B, hB⟩ := hT.norm.bddAbove_range_of_hasCompactSupport hcompactT.norm
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (p : M) : |T p| ≤ C := (hB ⟨p, rfl⟩).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro scale τ hs hτ D hD f hf hcharts x hx
  exact first_profile_value_bound_of_trace_charts T C scale τ hC hs hτ D hD f hf hcharts
    (fun p _ => hbound p) x hx

/-- For compactly supported prepared initial data the compact maximum
principle supplies the inner-sphere input of the end barrier, uniformly over
the chartwise solutions and their truncations. -/
theorem eventually_outer_height_of_compactly_supported_tensor
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (chart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : chart.HasRequiredDecay data) (supportRegion : Set M) (hc : IsCompact supportRegion)
    (hK : ∀ p ∉ supportRegion, data.secondFundamentalForm p = 0) :
    ∃ C ≥ (0 : ℝ), ∀ (scale epsilon τ : ℝ) (hs : 0 < scale), 0 < epsilon → 0 < τ →
    let g := chart.metricInCoordinates data
    ∀ᶠ R : ℝ in atTop, ∀ (D : Set M), IsCompact D →
    ∀ (F : M → ℝ), ContinuousOn F D →
      HasFirstTraceCharts D F (data.intrinsicTrace data.secondFundamentalForm) scale τ hs →
      let f := F ∘ chart.chart.symm
      ∀ j : SpatialPoint → Input,
      (∀ y ∈ outerShell R, chart.chart.symm y ∈ D) →
      (∀ y, ‖y‖ = R → f y = 0) →
      (∀ y, R / 2 < ‖y‖ → ‖y‖ < R →
        ContDiffAt ℝ 2 f y ∧ (j y).2.2.2 = coordinateHessian g f y ∧
          traceValue (g y)⁻¹ 0 scale hs (j y) = τ * f y) →
      ∀ (x : SpatialPoint) (L : SpatialPoint →L[ℝ] ℝ), ‖x‖ = R →
        HasFDerivWithinAt f L (outerShell R) x →
        (∀ i, (j x).2.2.1 i = L (spatialDirection i)) → (j x).1 = 0 →
        Real.sqrt (slopeNormSq (g x)⁻¹ (j x)) ≤ 20 * (C / τ) / R ∧
          -epsilon / 2 < height (g x)⁻¹ scale hs (j x) ∧ height (g x)⁻¹ scale hs (j x) ≤ 0 := by
  let T := data.intrinsicTrace data.secondFundamentalForm
  have hcontinuous : Continuous T := continuous_iff_continuousAt.mpr fun _ =>
    (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).continuousAt
  have hsupport : HasCompactSupport T := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro p hp
    by_contra hout
    apply hp
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [show T p = _ from data.intrinsicTrace_eq_sum data.secondFundamentalForm p
      (stdOrthonormalBasis ℝ (SpatialTangent p)), hK p hout]
    simp
  obtain ⟨C, hC, hglobal⟩ := exists_uniform_first_profile_value_bound T hcontinuous hsupport
  refine ⟨C, hC, ?_⟩
  intro scale epsilon τ hs he hτ g
  filter_upwards [eventually_canonical_outer_height chart data hdecay scale epsilon (C / τ) τ
    hs he (div_nonneg hC hτ.le) hτ, eventually_gt_atTop (2 * chart.radius)] with R houter hlarge
  intro D hD F hF hcharts f j hdom hout heq x L hx hL hd hz
  have hR : 0 < R := lt_trans (by linarith only [chart.radius_pos]) hlarge
  have htarget : MapsTo id (outerShell R) chart.chart.target := by
    intro y hy
    rw [chart.chart_target]
    change chart.radius < ‖y‖
    linarith only [hlarge, hy.1]
  have hcont : ContinuousOn f (outerShell R) :=
    hF.comp (chart.chart.continuousOn_symm.mono htarget) hdom
  apply houter f j hcont _ hout heq x L hx hL hd hz
  intro y hy
  exact hglobal scale τ hs hτ D hD F hF hcharts _ (hdom y ⟨hy.ge, by rw [hy]; linarith only [hR]⟩)

end JSPPenrose.FixedProfileJet

