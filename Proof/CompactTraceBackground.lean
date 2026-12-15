module

public import UniformStrongSecond
public import ProfileEstimates.AdaptedNormalCoordinates

/-! Uniform bounds for the fixed physical geometry on a compact coordinate set. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Set Filter Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

private theorem smooth_ricci_entry {g : TensorField} {x : SpatialPoint}
    (hg : ContDiffAt ℝ ∞ g x) (hd : (g x).det ≠ 0) (i j : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => coordinateRicci g y i j) x := by
  have hc := contDiffAt_coordinateChristoffel hg hd
  have hp (l a b d : SpatialIndex) :
      ContDiffAt ℝ ∞ (partialDerivative l (fun y => coordinateChristoffel g y a b d)) x :=
    ((hc a b d).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (ContDiffAt.sum fun a _ => (hp a a i j).sub (hp j a i a)).add
    (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((hc a a b).mul (hc b i j)).sub ((hc a j b).mul (hc b i a)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- All constants use the fixed data and compact coordinate set. The cap is an
upper bound for the zeroth-order capillary forcing on the family. -/
theorem compact_trace_background (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {K : Set SpatialPoint} (hc : IsCompact K) (hne : K.Nonempty) (ht : K ⊆ c.chart.target)
    (cap : ℝ) :
    ∃ B ≥ (1:ℝ), cap ≤ B ∧ ∃ ν > (0:ℝ), ∀ y ∈ K,
      (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ B) ∧
      (∀ i, c.metricInCoordinates data y i i ≤ B) ∧
      ν ≤ c.volumeDensity data y ∧ c.volumeDensity data y ≤ B ∧
      (∀ i j, |c.tensorInCoordinates data y i j| ≤ B) ∧
      (∀ a i j, |coordinateChristoffel (c.metricInCoordinates data) y a i j| ≤ B) ∧
      (∀ i j, |coordinateRicci (c.metricInCoordinates data) y i j| ≤ B^2) ∧
      ‖coordinatePrincipal (c.metricInCoordinates data) y‖ ≤ B := by
  let g := c.metricInCoordinates data
  let G := fun x => (g x)⁻¹
  let L := c.tensorInCoordinates data
  let Γ : SpatialPoint → SpatialIndex → CovariantTensor := coordinateChristoffel g
  let Ric : TensorField := coordinateRicci g
  let P := coordinatePrincipal g
  have hg (y : SpatialPoint) (hy : y ∈ K) := c.metricInCoordinates_contDiffAt data (ht hy)
  have hd (y : SpatialPoint) (hy : y ∈ K) := (c.metricInCoordinates_posDef data (ht hy)).det_pos.ne'
  have hg' : ContinuousOn g K := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have hG : ContinuousOn G K := fun y hy =>
    (contDiffAt_tensor_inverse (hg y hy) (hd y hy)).continuousAt.continuousWithinAt
  have hL : ContinuousOn L K := fun y hy => (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (chart_prepared_tensor_regular c data y (ht hy) i j).continuousAt).continuousWithinAt
  have hΓ : ContinuousOn Γ K := fun y hy => (continuousAt_pi.mpr fun a =>
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (contDiffAt_coordinateChristoffel (hg y hy) (hd y hy) a i j).continuousAt).continuousWithinAt
  have hRic : ContinuousOn Ric K := fun y hy => (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (smooth_ricci_entry (hg y hy) (hd y hy) i j).continuousAt).continuousWithinAt
  have hP : ContinuousOn P K := RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hG
  let vol := c.volumeDensity data
  have hv : ContinuousOn vol K := (c.volumeDensity_continuousOn data).mono ht
  obtain ⟨y₀,hy₀,hmin⟩ := hc.exists_isMinOn hne hv
  let total := fun y => ‖G y‖ + ‖g y‖ + vol y + ‖L y‖ + ‖Γ y‖ + ‖Ric y‖ + ‖P y‖
  have htotal : ContinuousOn total K := (((((hG.norm.add hg'.norm).add hv).add hL.norm).add hΓ.norm).add hRic.norm).add hP.norm
  obtain ⟨upper,hupper⟩ := hc.bddAbove_image htotal
  let B := max 1 (max cap upper)
  have hB : 1 ≤ B := le_max_left _ _
  have hcB : cap ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨B,hB,hcB,vol y₀,c.volumeDensity_pos data (ht hy₀),?_⟩
  intro y hy
  have htB : total y ≤ B := (hupper ⟨y,hy,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  dsimp only [total] at htB
  have hv0 : 0 ≤ vol y := c.volumeDensity_nonneg data y
  have hn₁ := norm_nonneg (G y)
  have hn₂ := norm_nonneg (g y)
  have hn₃ := norm_nonneg (L y)
  have hn₄ := norm_nonneg (Γ y)
  have hn₅ := norm_nonneg (Ric y)
  have hn₆ := norm_nonneg (P y)
  have hsum : ‖G y‖ ≤ B ∧ ‖g y‖ ≤ B ∧ vol y ≤ B ∧ ‖L y‖ ≤ B ∧
      ‖Γ y‖ ≤ B ∧ ‖Ric y‖ ≤ B ∧ ‖P y‖ ≤ B := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [htB,hv0,hn₁,hn₂,hn₃,hn₄,hn₅,hn₆]
  rcases hsum with ⟨hg₁,hg₂,hvol,hk,hconn,hric,hpr⟩
  have he (A : CovariantTensor) (i j : SpatialIndex) : |A i j| ≤ ‖A‖ := Matrix.norm_apply_le_norm A
  refine ⟨fun i => (le_abs_self _).trans ((he (G y) i i).trans hg₁),
    fun i => (le_abs_self _).trans ((he (g y) i i).trans hg₂), isMinOn_iff.mp hmin y hy, hvol,
    fun i j => (he (L y) i j).trans hk, fun a i j => (he (Γ y a) i j).trans
      ((norm_le_pi_norm (Γ y) a).trans hconn), fun i j => (he (Ric y) i j).trans
      (hric.trans (by nlinarith only [hB, sq_nonneg (B-1)])),hpr⟩

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.compact_trace_background

