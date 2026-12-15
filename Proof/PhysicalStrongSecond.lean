module

public import SecondFluxState
public import StrongSecondBalance

/-! Pointwise expansion of the physical scalar balance on the open part of a chart. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Set Filter MeasureTheory Matrix Metric Manifold SmoothCoordinateChart CoupledWarp CompactFlatHessian
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem original_classical_second_equation (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s δ τ ε size : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f z : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 2 z U)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (hρ : ContinuousOn ρ U)
    (h₀ : ContinuousOn P₀ U) (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty)
    (hw : CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z (c.tensorInCoordinates data) ρ P₀ P₁ penalty)
    (y : SpatialPoint) (hy : y ∈ U) :
    let P := secondFluxStateMaps c data scale hs ∘ fieldFluxState f z
    let A : TensorField := fun x i k => chartHeightAxial c data scale hs z f x i k
    let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z (c.tensorInCoordinates data) ρ P₀ P₁ penalty
    (4*chartFluxWeight c data scale hs z f y)*principalValue A z y =
      (∑ k, ((∑ i, partialDerivative k (fun x => (P x).1 i k) y * partialDerivative i z y) +
        max (1-s) 0 * partialDerivative k (fun x => (P x).2 k) y)) - S y := by
  intro P A S
  let b := max (1-s) 0
  let Q : SpatialPoint → CartesianPoint := fun x k => (∑ i, (P x).1 i k*partialDerivative i z x)+b*(P x).2 k
  have hP (x : SpatialPoint) (hx : x ∈ U) : ContDiffAt ℝ 1 P x := by
    exact (second_flux_state_smooth c data scale hs (fieldFluxState f z x) (hu hx)).comp x
      (contDiffAt_id.prodMk (((hz.contDiffAt (ho.mem_nhds hx)).of_le (by norm_num)).prodMk
        ((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num))))
  have hQ : ContDiffOn ℝ 1 Q U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_pi.mpr
    intro k
    have hpart (i : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative i z) x :=
      ((hz.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
    exact (ContDiffAt.sum fun i _ => (contDiffAt_pi.mp (contDiffAt_pi.mp (hP x hx).fst i) k).mul (hpart i)).add
      (contDiffAt_const.mul (contDiffAt_pi.mp (hP x hx).snd k))
  have hmatch (x : SpatialPoint) (hx : x ∈ U) (k : SpatialIndex) :
      Q x k = canonicalCoordinateFlux c data scale s hs f z (c.tensorInCoordinates data) k x := by
    rw [canonical_coordinate_flux_eq c data scale s hs f z (c.tensorInCoordinates data) x (hu hx) k]
    obtain ⟨hentry,hd⟩ := second_flux_state_matches c data scale s hs f z x k
    change (∑ i, _ * _) + _ = _
    apply congrArg₂ (·+·) _ hd
    unfold chartScalarFlux
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (secondFluxStateMaps c data scale hs (fieldFluxState f z x)).1 i k * _ = _
    rw [hentry]; ring
  have hK : ContinuousOn (c.tensorInCoordinates data) U := fun x hx =>
    (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
      (chart_prepared_tensor_regular c data x (hu hx) i k).continuousAt).continuousWithinAt
  have hS := canonical_coordinate_bulk_continuousOn c data scale s δ τ ε size hs ho hu f z
    (c.tensorInCoordinates data) hf (hz.of_le (by norm_num)) hK ρ P₀ P₁ penalty hρ h₀ h₁ hp
  have he : spatialDivergence Q y = S y := by
    apply divergence_from_scalar_tests ho Q S hQ hS _ y hy
    intro t ht hc hsupp
    apply Eq.trans _ (hw t ht hc hsupp)
    apply Finset.sum_congr rfl
    intro k _
    apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    exact congrArg (fun v : ℝ => v*partialDerivative k t x) (hmatch x hx k)
  have hA (i k : SpatialIndex) := (second_flux_state_matches c data scale s hs f z y k).1 i
  exact (weighted_principal_from_divergence (A:=A) (P:=P) (w:=fun x => 4*chartFluxWeight c data scale hs z f x)
    b y (hz.contDiffAt (ho.mem_nhds hy)) (hP y hy) hA Q Filter.EventuallyEq.rfl).trans (by rw [he])

private theorem flux_derivative_components (P : SpatialPoint → CovariantTensor × CartesianPoint)
    (y : SpatialPoint) (hp : DifferentiableAt ℝ P y) (k : SpatialIndex) :
    (∀ i, |partialDerivative k (fun x => (P x).1 i k) y| ≤ ‖fderiv ℝ P y‖) ∧
      |partialDerivative k (fun x => (P x).2 k) y| ≤ ‖fderiv ℝ P y‖ := by
  let d := spatialDirection k
  let L := fderiv ℝ P y
  have hnorm : ‖L d‖ ≤ ‖L‖ := by simpa [d,spatialDirection] using L.le_opNorm d
  have hfst (i : SpatialIndex) : partialDerivative k (fun x => (P x).1 i k) y = (L d).1 i k := by
    have h := ((tensorEntryMap i k).hasFDerivAt.comp y hp.hasFDerivAt.fst).fderiv
    exact congrArg (fun T : SpatialPoint →L[ℝ] ℝ => T d) h
  have hsnd : partialDerivative k (fun x => (P x).2 k) y = (L d).2 k := by
    have h := ((ContinuousLinearMap.proj k : CartesianPoint →L[ℝ] ℝ).hasFDerivAt.comp y hp.hasFDerivAt.snd).fderiv
    exact congrArg (fun T : SpatialPoint →L[ℝ] ℝ => T d) h
  constructor
  · intro i
    rw [hfst]
    exact ((L d).1.norm_apply_le_norm (i:=i) (j:=k)).trans ((le_max_left _ _).trans hnorm)
  · rw [hsnd]
    exact ((norm_le_pi_norm (L d).2 k)).trans ((le_max_right _ _).trans hnorm)

/-- The first derivative terms from the strong equation have at most quadratic
growth in the gradient of the second field and second derivative of the first. -/
theorem second_flux_product_growth {P : SpatialPoint → CovariantTensor × CartesianPoint}
    (f z : SpatialPoint → ℝ) (y : SpatialPoint) (b C : ℝ) (hb : |b| ≤ 1) (hC : 0 ≤ C)
    (hp : DifferentiableAt ℝ P y)
    (hd : ‖fderiv ℝ P y‖ ≤ C*(1+‖_root_.gradient z y‖+‖iteratedFDeriv ℝ 2 f y‖)) :
    |∑ k, ((∑ i, partialDerivative k (fun x => (P x).1 i k) y * partialDerivative i z y) +
      b*partialDerivative k (fun x => (P x).2 k) y)| ≤
        30*C*(1+‖_root_.gradient z y‖^2+‖iteratedFDeriv ℝ 2 f y‖^2) := by
  let d := ‖_root_.gradient z y‖
  let h := ‖iteratedFDeriv ℝ 2 f y‖
  let L := ‖fderiv ℝ P y‖
  have hL : 0 ≤ L := norm_nonneg _
  have hd₀ : 0 ≤ d := norm_nonneg _
  have hH : 0 ≤ h := norm_nonneg _
  have hcell (k i : SpatialIndex) : |partialDerivative k (fun x => (P x).1 i k) y * partialDerivative i z y| ≤ L*d := by
    rw [abs_mul]
    exact mul_le_mul ((flux_derivative_components P y hp k).1 i) (abs_partialD_le_norm_gradient z y i) (abs_nonneg _) hL
  have hrow (k : SpatialIndex) : |(∑ i, partialDerivative k (fun x => (P x).1 i k) y * partialDerivative i z y) +
      b*partialDerivative k (fun x => (P x).2 k) y| ≤ 3*(L*d)+L := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact (Finset.sum_le_sum (fun i _ => hcell k i)).trans_eq (by simp)
    · rw [abs_mul]
      exact (mul_le_mul hb (flux_derivative_components P y hp k).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun k _ => hrow k)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change 3*(3*(L*d)+L) ≤ 30*C*(1+d^2+h^2)
  have hp' : 3*(3*(L*d)+L) ≤ C*(9*d+3)*(1+d+h) := by
    have hmul := mul_le_mul_of_nonneg_right hd (show 0 ≤ 9*d+3 by positivity)
    change L*(9*d+3) ≤ (C*(1+d+h))*(9*d+3) at hmul
    linarith only [hmul]
  apply hp'.trans
  rw [mul_assoc,show 30*C*(1+d^2+h^2)=C*(30*(1+d^2+h^2)) by ring]
  apply mul_le_mul_of_nonneg_left _ hC
  nlinarith only [sq_nonneg (d-h),sq_nonneg (d-1),sq_nonneg (h-1),sq_nonneg d,sq_nonneg h]

end JSPPenrose.FixedProfileJet
