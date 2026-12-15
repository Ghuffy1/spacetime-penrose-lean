module

public import JSPPenrose.WeakBoundaryNeumann
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

namespace JSPPenrose.HalfSpaceClassicalWeakForm

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-- The strip test is one at the face and vanishes beyond distance 1 / (n + 1). -/
def boundaryStrip (normal : SpatialIndex) (n : ℕ) (point : SpatialPoint) : ℝ :=
  1 - Real.smoothTransition (((n : ℝ) + 1) * point normal)

theorem boundaryStrip_contDiff (normal : SpatialIndex) (n : ℕ) :
    ContDiff ℝ ∞ (boundaryStrip normal n) := by
  unfold boundaryStrip
  fun_prop

theorem boundaryStrip_mem_Icc (normal : SpatialIndex) (n : ℕ) (point : SpatialPoint) :
    boundaryStrip normal n point ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem boundaryStrip_eq_one {normal : SpatialIndex} {point : SpatialPoint}
    (hface : point normal = 0) (n : ℕ) : boundaryStrip normal n point = 1 := by
  simp [boundaryStrip, hface]

theorem partialDerivative_boundaryStrip (normal index : SpatialIndex) (n : ℕ)
    (point : SpatialPoint) :
    partialDerivative index (boundaryStrip normal n) point =
      if index = normal then
        - (deriv Real.smoothTransition (((n : ℝ) + 1) * point normal) * ((n : ℝ) + 1))
      else 0 := by
  let projection : SpatialPoint →L[ℝ] ℝ := ((n : ℝ) + 1) • EuclideanSpace.proj normal
  have htransition : DifferentiableAt ℝ Real.smoothTransition (projection point) :=
    Real.smoothTransition.contDiffAt.differentiableAt (n := (1 : ℕ∞)) (by norm_num)
  have hderiv : HasFDerivAt (boundaryStrip normal n)
      ((0 : SpatialPoint →L[ℝ] ℝ) -
        deriv Real.smoothTransition (projection point) • projection) point :=
    (hasFDerivAt_const (1 : ℝ) point).sub
      (htransition.hasDerivAt.comp_hasFDerivAt point projection.hasFDerivAt)
  rw [partialDerivative, hderiv.fderiv]
  by_cases h : index = normal
  · subst index
    simp [projection, spatialDirection]
  · have hsymm : normal ≠ index := Ne.symm h
    simp [projection, spatialDirection, h, hsymm]

theorem partialDerivative_boundaryStrip_normal_nonpos
    (normal : SpatialIndex) (n : ℕ) (point : SpatialPoint) :
    partialDerivative normal (boundaryStrip normal n) point ≤ 0 := by
  rw [partialDerivative_boundaryStrip, ite_eq_left rfl, neg_nonpos]
  exact mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (by positivity)

private theorem boundaryStrip_eventually_eq_zero {normal : SpatialIndex} {point : SpatialPoint}
    (hpositive : 0 < point normal) :
    ∀ᶠ n : ℕ in atTop, boundaryStrip normal n point = 0 := by
  obtain ⟨threshold, hthreshold⟩ := exists_nat_ge (1 / point normal)
  filter_upwards [eventually_ge_atTop threshold] with n hn
  have hcast : (threshold : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hscaled : 1 ≤ ((n : ℝ) + 1) * point normal :=
    (div_le_iff₀ hpositive).mp (by linarith)
  simp [boundaryStrip, Real.smoothTransition.one_of_one_le hscaled]

theorem integrable_boundaryStrip_mul (normal : SpatialIndex) (n : ℕ)
    {measure : Measure SpatialPoint} {function : SpatialPoint → ℝ}
    (hfunction : Integrable function measure) :
    Integrable (fun point => boundaryStrip normal n point * function point) measure := by
  refine hfunction.mono
    ((boundaryStrip_contDiff normal n).continuous.aestronglyMeasurable.mul
      hfunction.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun point => by
    rw [norm_mul, Real.norm_eq_abs (boundaryStrip normal n point),
      abs_of_nonneg (boundaryStrip_mem_Icc normal n point).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (boundaryStrip_mem_Icc normal n point).2

theorem tendsto_integral_boundaryStrip_mul (normal : SpatialIndex)
    {upperRegion : Set SpatialPoint}
    (hregion : MeasurableSet upperRegion)
    (hpositive : ∀ point ∈ upperRegion, 0 < point normal)
    {function : SpatialPoint → ℝ} (hfunction : IntegrableOn function upperRegion volume) :
    Tendsto (fun n => ∫ point in upperRegion,
      boundaryStrip normal n point * function point) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := volume.restrict upperRegion)
    (F := fun n point => boundaryStrip normal n point * function point)
    (f := fun _ : SpatialPoint => (0 : ℝ)) (fun point => ‖function point‖)
    (fun n => (integrable_boundaryStrip_mul normal n hfunction).aestronglyMeasurable)
    hfunction.norm
    (fun n => Eventually.of_forall fun point => by
      rw [norm_mul, Real.norm_eq_abs (boundaryStrip normal n point),
        abs_of_nonneg (boundaryStrip_mem_Icc normal n point).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (boundaryStrip_mem_Icc normal n point).2)
    ((ae_restrict_mem hregion).mono fun point hpoint =>
      tendsto_const_nhds.congr' ((boundaryStrip_eventually_eq_zero (hpositive point hpoint)).mono
        fun n hn => by simp only [hn, zero_mul]))

end JSPPenrose.HalfSpaceClassicalWeakForm
