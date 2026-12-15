module
public import JSPPenrose.PhysicalDropInputs
public import Freezing.FromValues
import all Freezing.FromValues
import all ProfileEstimates.UniformProfileRegularity

@[expose] public section
noncomputable section
namespace JSPPenrose.GradientPhase
open MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet FixedAxisFreezing CoupledWarp
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem deficit_principal_matrix (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (y : SpatialPoint)
    (hy : y ∈ c.chart.target) :
    chartDeficitPrincipal c data scale hs f Z y = (c.volumeDensity data y/2) •
      Elliptic.matrixCLM (fun i j => chartHeightAxial c data scale hs Z f y i j) := by
  let A : CovariantTensor := fun i j => chartHeightAxial c data scale hs Z f y i j
  have hpos : A.PosDef := by
    rw [show A = _ from chart_axial_eq_trace_principal c data scale hs f Z y hy]
    exact tracePrincipal_posDef _ (c.metricInCoordinates_posDef data hy).inv _ _ _
  have hsym (i j) : A i j = A j i := by simpa using hpos.isHermitian.apply j i
  apply ContinuousLinearMap.ext
  intro v
  change (∑ k : SpatialIndex, (∑ i : SpatialIndex, (c.volumeDensity data y*A i k/2) •
    (EuclideanSpace.proj i : SpatialPoint →L[ℝ] ℝ)).smulRight (spatialDirection k)) v =
    ((c.volumeDensity data y/2) • Elliptic.matrixCLM A) v
  apply PiLp.ext
  intro j
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.proj, smul_eq_mul]
  fin_cases j <;> simp [spatialDirection, Fin.sum_univ_three, Elliptic.matrixCLM_apply,
    hsym 1 0, hsym 2 0, hsym 2 1] <;> ring

private theorem near_metric_lower {G : CovariantTensor} (hh : ‖Elliptic.matrixCLM G-1‖ ≤ 1/2)
    (v : SpatialPoint) : (1/2:ℝ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp := by
  have hb := (abs_real_inner_le_norm ((Elliptic.matrixCLM G-1) v) v).trans
    (mul_le_mul_of_nonneg_right ((Elliptic.matrixCLM G-1).le_opNorm v) (norm_nonneg v))
  have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)
  rw [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM] at hb
  unfold Elliptic.matrixCLM at hm
  nlinarith only [(abs_le.mp hb).1,hm]

private theorem near_metric_diagonal {G : CovariantTensor} (hh : ‖Elliptic.matrixCLM G-1‖ ≤ 1/2)
    (i : SpatialIndex) : G i i ≤ 2 := by
  let e := EuclideanSpace.single i (1:ℝ)
  have hn : ‖e‖=1 := by simp [e,EuclideanSpace.single]
  have he : (Elliptic.matrixCLM G e) i = G i i := by
    change (G *ᵥ Pi.single i 1) i = G i i
    simp
  have hb : ‖Elliptic.matrixCLM G‖ ≤ 2 := by
    simpa [sub_add_cancel] using (show ‖(Elliptic.matrixCLM G-1)+1‖ ≤ 2 from
      (norm_add_le _ _).trans (by have h1 : ‖(1 : SpatialPoint →L[ℝ] SpatialPoint)‖ ≤ 1 := ContinuousLinearMap.norm_id_le; linarith))
  calc G i i ≤ |G i i| := le_abs_self _
       _ = ‖(Elliptic.matrixCLM G e) i‖ := by rw [he,Real.norm_eq_abs]
       _ ≤ ‖Elliptic.matrixCLM G e‖ := PiLp.norm_apply_le _ _
       _ ≤ ‖Elliptic.matrixCLM G‖ * ‖e‖ := (Elliptic.matrixCLM G).le_opNorm _
       _ ≤ 2 := by simpa [hn] using hb

/-- The actual half-density principal in a near-Euclidean chart has ellipticity and
operator bounds fixed before the solution. No regularity of the fields is needed here. -/
theorem physical_deficit_ellipticity (scale floor ceiling ν V : ℝ)
    (hs : 0 < scale) (hν : 0 < ν) (hV : 0 ≤ V) :
    ∃ κ > (0:ℝ), ∃ Λ ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (f Z : SpatialPoint → ℝ) (y : SpatialPoint), y ∈ c.chart.target →
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ 1/2 →
      ν ≤ c.volumeDensity data y → c.volumeDensity data y ≤ V →
      floor ≤ c.profileHeightInChart data scale hs Z f y → Z y ≤ ceiling →
      ‖chartDeficitPrincipal c data scale hs f Z y‖ ≤ Λ ∧
      ∀ v : SpatialPoint, κ*‖v‖^2 ≤ inner ℝ (chartDeficitPrincipal c data scale hs f Z y v) v := by
  obtain ⟨k,hk,_,_,_,_,hrel⟩ := uniform_slope_equation_coefficients (M := M)
    scale floor ceiling 0 2 0 hs le_rfl (by norm_num) le_rfl
  refine ⟨ν*k/4,by positivity,3*V,by positivity,?_⟩
  intro c data f Z y hy hM hρ hρ' ht hZ
  let G := (c.metricInCoordinates data y)⁻¹
  let A : CovariantTensor := fun i j => chartHeightAxial c data scale hs Z f y i j
  have hd (i) : G i i ≤ 2 := near_metric_diagonal hM i
  have hrel' := (hrel c data f Z (fun _ => 0) 0 0 y hy (by norm_num) hd
    (by simp) ht hZ (by simp)).2.2
  have hA : A = _ := chart_axial_eq_trace_principal c data scale hs f Z y hy
  have he (i j) : |A i j| ≤ 2 := by
    rw [hA]
    exact trace_principal_entry_bound (c.metricInCoordinates_posDef data hy).inv scale hs _ 2 (by norm_num) hd i j
  rw [deficit_principal_matrix c data scale hs f Z y hy]
  change ‖(c.volumeDensity data y/2) • Elliptic.matrixCLM A‖ ≤ _ ∧ _
  have hρp := (c.volumeDensity_pos data hy).le
  constructor
  · have hop : ‖Elliptic.matrixCLM A‖ ≤ (3:ℝ)*2 := EllipticPdes.DivForm.norm_toEuclideanCLM_le (by norm_num) he
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith only [hρ',mul_le_mul_of_nonneg_left hop hρp]
  · intro v
    change _ ≤ inner ℝ (((c.volumeDensity data y/2) • Elliptic.matrixCLM A) v) v
    rw [smul_apply,real_inner_smul_left, real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
    have hl : k*((1/2:ℝ)*‖v‖^2) ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp :=
      (mul_le_mul_of_nonneg_left (near_metric_lower hM v) hk.le).trans (hrel' v.ofLp).1
    have hρk := mul_le_mul_of_nonneg_right hρ (mul_nonneg hk.le (sq_nonneg ‖v‖))
    nlinarith only [mul_le_mul_of_nonneg_left hl hρp,hρk]

/-- The actual drift and principal are continuous on every open interior chart of a
classical solution. Quantitative derivative bounds do not enter this conclusion. -/
theorem physical_deficit_coefficients_continuous (c : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (scale τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint}
    (ho : IsOpen U) (hu : U ⊆ c.chart.target) (f Z : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ 2 f U) (hZ : ContDiffOn ℝ 1 Z U) :
    ContinuousOn (chartDeficitPrincipal c data scale hs f Z) U ∧
    ContinuousOn (chartDeficitDrift c data scale τ a hs f Z (c.tensorInCoordinates data)) U := by
  let A : TensorField := fun y i j => chartHeightAxial c data scale hs Z f y i j
  have hA := (chart_axial_continuous c data scale hs ho hu hZ hf).2
  have hρ := (c.volumeDensity_continuousOn data).mono hu
  constructor
  · have hc : ContinuousOn A U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hA i j
    have hlin : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    apply ((hρ.div_const 2).smul (hlin.comp_continuousOn hc)).congr
    intro y hy
    exact deficit_principal_matrix c data scale hs f Z y (hu hy)
  let t := c.profileHeightInChart data scale hs Z f
  let l := fun y => profileLapse scale (t y)
  let q := c.profileSlopeSquareInChart data f
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hZ hf).continuousOn
  have hl : ContinuousOn l U := (profileLapse_contDiff scale).continuous.comp_continuousOn ht
  have hq : ContinuousOn q U := fun y hy =>
    (c.profileSlopeSquareInChart_contDiffAt data (hu hy) (hf.contDiffAt (ho.mem_nhds hy))).continuousAt.continuousWithinAt
  have hden (y) (hy : y ∈ U) : 0 < 1+l y^2*q y := by
    have h := c.profileSlopeSquareInChart_nonneg data f (hu hy)
    change 0 ≤ q y at h
    positivity
  have htr : ContinuousOn (chartTensorTrace c data scale hs Z f (c.tensorInCoordinates data)) U := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (hA i j).mul fun y hy => (chart_prepared_tensor_regular c data y (hu hy) i j).continuousAt.continuousWithinAt
  have hforce : ContinuousOn (chartNormalizedFirstForcing c data scale τ a hs f Z (c.tensorInCoordinates data)) U :=
    ((continuousOn_const.mul hf.continuousOn).sub (continuousOn_const.mul htr)).div
      (hl.div ((continuousOn_const.add ((hl.pow 2).mul hq)).sqrt)
        (fun y hy => (Real.sqrt_pos.mpr (hden y hy)).ne'))
      (fun y hy => (div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (hden y hy))).ne')
  apply continuousOn_finsetSum
  intro i _
  have hv : ContinuousOn (fun y => jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) i) U :=
    fun y hy => (chart_raised_gradient_regular c data f y (hu hy) (hf.contDiffAt (ho.mem_nhds hy)) i).continuousAt.continuousWithinAt
  exact ((hρ.mul hforce).mul hv).smul continuousOn_const

end JSPPenrose.GradientPhase
