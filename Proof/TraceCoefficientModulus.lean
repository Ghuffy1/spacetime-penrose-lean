module

public import InteriorTraceRegularity
public import ProfileEstimates.FiniteProfileJetContinuity

/-! Uniform freezing of the actual axial matrix from value and first-field regularity. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter Set Metric Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

abbrev TraceState := CovariantTensor × ℝ × (SpatialPoint →L[ℝ] ℝ)

private def jetOfTraceState (s : TraceState) : FixedProfileJet.Input :=
  (s.2.1,0,fun i => s.2.2 (spatialDirection i),0)

private def axialFromTraceState (scale : ℝ) (hs : 0 < scale) (s : TraceState) : CovariantTensor :=
  tracePrincipal s.1 scale hs (jetOfTraceState s)

private theorem trace_state_axial_continuous (scale : ℝ) (hs : 0 < scale) :
    Continuous (axialFromTraceState scale hs) := by
  have hj : Continuous jetOfTraceState := by
    apply continuous_prodMk.mpr
    refine ⟨continuous_fst.comp continuous_snd,continuous_prodMk.mpr
      ⟨continuous_const,continuous_prodMk.mpr ⟨?_,continuous_const⟩⟩⟩
    apply continuous_pi
    exact fun i => (continuous_snd.comp continuous_snd).clm_apply continuous_const
  have hG : Continuous (fun s : TraceState => s.1) := continuous_fst
  have hc := (continuous_scalar_fields (fun s : TraceState => s.1) jetOfTraceState scale hs hG hj).2.2.2.2.2
  have hv : Continuous (fun s : TraceState => FixedProfileJet.gradient s.1 (jetOfTraceState s)) :=
    hG.matrix_mulVec hj.snd.snd.fst
  exact hG.sub (hc.smul (hv.matrix_vecMulVec hv))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem trace_state_matches_chart (scale : ℝ) (hs : 0 < scale) (c : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ) (x : SpatialPoint) (hx : x ∈ c.chart.target) :
    axialFromTraceState scale hs ((c.metricInCoordinates data x)⁻¹,Z x,fderiv ℝ f x) =
      chartHeightAxial c data scale hs Z f x := by
  exact (chart_axial_eq_trace_principal c data scale hs f Z x hx).symm

private theorem uniform_power_small (H : ℝ) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ r > (0:ℝ), ∀ t, 0 ≤ t → t < r → H*t^α < δ := by
  have hc : ContinuousAt (fun t : ℝ => H*t^α) 0 := continuousAt_const.mul
    (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
  have hz : H*(0:ℝ)^α < δ := by simpa only [Real.zero_rpow hα.ne',mul_zero] using hδ
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hc (Iio_mem_nhds hz))
  exact ⟨r,hr,fun t ht htr => hs (by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht] using htr)⟩

/-- Uniform modulus of the leading coefficient in matrix norm and operator
norm. Differentiability of the second field is unnecessary here. The Hölder
bounds can be taken on a smaller set W within a fixed compact chart. -/
theorem chart_axial_matrix_freezes_uniformly
    (scale floor ceiling Hf Hz α β : ℝ) (hs : 0 < scale)
    (hα : 0 < α) (hβ : 0 < β) (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (V : Set SpatialPoint) (hV : IsCompact V) (hVt : V ⊆ c.chart.target) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ (W : Set SpatialPoint) (f Z : SpatialPoint → ℝ), W ⊆ V →
      (∀ x ∈ W, ‖Elliptic.matrixCLM (c.metricInCoordinates data x)⁻¹-1‖ ≤ 1/2 ∧
        floor ≤ c.profileHeightInChart data scale hs Z f x ∧ Z x ≤ ceiling) →
      (∀ x ∈ W, ∀ y ∈ W, dist x y < r →
        ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ Hf*(dist x y)^α ∧ |Z x-Z y| ≤ Hz*(dist x y)^β) →
      let A : TensorField := fun y i j => chartHeightAxial c data scale hs Z f y i j
      ∀ x ∈ W, ∀ y ∈ W, dist x y < r →
        ‖A x-A y‖ < ε ∧ ‖Elliptic.matrixCLM (A x)-Elliptic.matrixCLM (A y)‖ < ε := by
  let G := fun x => (c.metricInCoordinates data x)⁻¹
  have hG : ContinuousOn G V := fun x hx =>
    (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hVt hx))
      (c.metricInCoordinates_posDef data (hVt hx)).det_pos.ne').continuousAt.continuousWithinAt
  obtain ⟨B,hB,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  let K : Set TraceState := (G '' V) ×ˢ (Icc floor ceiling ×ˢ closedBall 0 B)
  have hK : IsCompact K := (hV.image_of_continuousOn hG).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  let out := fun s : TraceState =>
    (axialFromTraceState scale hs s,Elliptic.matrixCLM (axialFromTraceState scale hs s))
  have hA := trace_state_axial_continuous scale hs
  have ho : Continuous out :=
    hA.prodMk (RegularizedNorm.matrixOperatorMap.continuous.comp hA)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous ho.continuousOn) ε hε
  obtain ⟨e₁,he₁,hm⟩ := Metric.uniformContinuousOn_iff.mp (hV.uniformContinuousOn_of_continuous hG) δ hδ
  obtain ⟨e₂,he₂,hf'⟩ := uniform_power_small Hf hα hδ
  obtain ⟨e₃,he₃,hz'⟩ := uniform_power_small Hz hβ hδ
  refine ⟨min e₁ (min e₂ e₃),lt_min he₁ (lt_min he₂ he₃),?_⟩
  intro W f Z hWV hg hmod A x hx y hy hxy
  let S := fun w => (G w,Z w,fderiv ℝ f w)
  have hW (w : SpatialPoint) (hw : w ∈ W) : S w ∈ K := by
    obtain ⟨hne,hfl,hce⟩ := hg w hw
    have hder := hgrad c data Z f w (hVt (hWV hw)) hne hfl hce
    have hn : ‖_root_.gradient f w‖ = ‖fderiv ℝ f w‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
    have hheight : c.profileHeightInChart data scale hs Z f w ≤ Z w :=
      (profileHeight_bounds scale hs (Z w,Real.sqrt (c.profileSlopeSquareInChart data f w))).2
    exact ⟨mem_image_of_mem _ (hWV hw),⟨hfl.trans hheight,hce⟩,mem_closedBall_zero_iff.mpr (hn ▸ hder)⟩
  obtain ⟨hdf,hz⟩ := hmod x hx y hy hxy
  obtain ⟨h₁,h₂,h₃⟩ := lt_min_iff.mp hxy |>.imp_right lt_min_iff.mp
  have hd : dist (S x) (S y) < δ := by
    change max (dist (G x) (G y)) (max (dist (Z x) (Z y)) (dist (fderiv ℝ f x) (fderiv ℝ f y))) < δ
    exact max_lt (hm x (hWV hx) y (hWV hy) h₁) (max_lt
      (by rw [Real.dist_eq]; exact hz.trans_lt (hz' _ dist_nonneg h₃))
      (by rw [dist_eq_norm]; exact hdf.trans_lt (hf' _ dist_nonneg h₂)))
  have hs' := hsmall (S x) (hW x hx) (S y) (hW y hy) hd
  change max (dist (axialFromTraceState scale hs _) (axialFromTraceState scale hs _))
    (dist (Elliptic.matrixCLM (axialFromTraceState scale hs _))
      (Elliptic.matrixCLM (axialFromTraceState scale hs _))) < ε at hs'
  have hx' : axialFromTraceState scale hs (S x) = A x :=
    trace_state_matches_chart scale hs c data Z f x (hVt (hWV hx))
  have hy' : axialFromTraceState scale hs (S y) = A y :=
    trace_state_matches_chart scale hs c data Z f y (hVt (hWV hy))
  rw [←hx',←hy']
  simpa only [dist_eq_norm] using max_lt_iff.mp hs'

end JSPPenrose.FixedAxisFreezing
