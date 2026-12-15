module

public import JSPPenrose.CordesBoundedHessianEnergy

/-! A common gradient square-energy budget from scalar values and the actual Cordes equation. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set

theorem exists_cordes_gradient_energy_from_value_bound
    (matrixBound defect : ℝ) (hmatrix : 0 ≤ matrixBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1) :
    ∀ (center : SpatialPoint) (inner outer amplitude sourceBound : ℝ),
      0 ≤ inner → inner < outer → 0 ≤ amplitude → 0 ≤ sourceBound →
      ∃ bound ≥ (0 : ℝ), ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) function →
        (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
        ContinuousOn source (closedBall center outer) →
        (∀ point ∈ closedBall center outer, |function point| ≤ amplitude) →
        (∀ point ∈ closedBall center outer, |source point| ≤ sourceBound) →
        (∀ point ∈ closedBall center outer,
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
        (∀ point ∈ closedBall center outer, ∀ row column,
          |coefficient point row column| ≤ matrixBound) →
        (∀ point ∈ closedBall center outer, principalValue coefficient function point = source point) →
        (∫ point in closedBall center inner, ‖gradient function point‖ ^ 2) ≤ bound := by
  obtain ⟨energyConstant, henergyConstant, henergy⟩ :=
    exists_cordes_hessian_energy_from_value_bound matrixBound defect hmatrix hdefect hdefectSmall
  obtain ⟨cutoffConstant, hcutoffConstant, hcutoff⟩ := exists_concentric_second_order_cutoff
  intro center inner outer amplitude sourceBound hinner hradii hamplitude hsourceBound
  let middle := (inner + outer) / 2
  let energyBound := energyConstant * volume.real (closedBall center outer) *
    (sourceBound ^ 2 + amplitude ^ 2 / (outer - middle) ^ 4)
  let derivativeBound := cutoffConstant / (middle - inner)
  let bound := 12 * amplitude ^ 2 * derivativeBound ^ 2 * volume.real (closedBall center middle) +
    6 * amplitude * Real.sqrt (volume.real (closedBall center middle) * energyBound)
  have hfirstRadius : inner < middle := by dsimp only [middle]; linarith
  have hsecondRadius : middle < outer := by dsimp only [middle]; linarith
  have hmiddle : 0 ≤ middle := hinner.trans hfirstRadius.le
  have hderivativeBound : 0 ≤ derivativeBound := by
    dsimp only [derivativeBound]
    exact div_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hcutoffConstant)
      (sub_nonneg.mpr hfirstRadius.le)
  refine ⟨bound, by dsimp only [bound]; positivity, ?_⟩
  intro coefficient function source hfunction hcoefficient hsource hvalue hsourceEstimate hclose hentries hequation
  have henergyActual : (∫ point in closedBall center middle, hessianSquare function point) ≤ energyBound :=
    henergy coefficient function source center middle outer amplitude sourceBound hmiddle hsecondRadius
      hamplitude hsourceBound hfunction hcoefficient hsource hvalue hsourceEstimate hclose hentries hequation
  obtain ⟨cutoff, hcutoffSmooth, hcompact, hsupport, hone, hcutoffValue, hfirst, _⟩ :=
    hcutoff center hinner hfirstRadius
  have hmiddleSubset : closedBall center middle ⊆ closedBall center outer :=
    closedBall_subset_closedBall hsecondRadius.le
  have hgradient := gradient_energy_from_cutoff function cutoff hfunction hcutoffSmooth hcompact
    center inner middle hsupport (fun point hpoint => (hone point hpoint).self_of_nhds)
    hcutoffValue derivativeBound amplitude hderivativeBound hamplitude hfirst
    (fun point hpoint => hvalue point (hmiddleSubset hpoint))
  have hroot := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left henergyActual (show 0 ≤ volume.real (closedBall center middle) from measureReal_nonneg))
  exact hgradient.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 6 * amplitude)))

end JSPPenrose.CompactFlatHessian
