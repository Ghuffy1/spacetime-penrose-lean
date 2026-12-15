module

public import JSPPenrose.Hessian
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
The Hilbert--Schmidt norm controls every unit-direction tensor pairing.
An axial trace equation then gives a quantitative lower bound for the
Hessian norm squared minus the Laplacian squared.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open scoped BigOperators ContDiff Manifold RealInnerProductSpace

namespace MetricContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem apply_sq_le_normSq_mul_norm_sq (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (first second : V) :
    (tensor first second) ^ 2 ≤ normSq tensor * ‖first‖ ^ 2 * ‖second‖ ^ 2 := by
  classical
  let basis := stdOrthonormalBasis ℝ V
  have hrowExpansion (index) : tensor (basis index) second =
      ∑ column, inner ℝ (basis column) second * tensor (basis index) (basis column) := by
    calc
      _ = tensor (basis index) (∑ column, inner ℝ (basis column) second • basis column) := by
        rw [basis.sum_repr' second]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have hrow (index) : (tensor (basis index) second) ^ 2 ≤
      ‖second‖ ^ 2 * ∑ column, (tensor (basis index) (basis column)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun column => inner ℝ (basis column) second)
      (fun column => tensor (basis index) (basis column))
    simpa only [← hrowExpansion index, basis.sum_sq_inner_right second] using h
  have hsum : (∑ index, (tensor (basis index) second) ^ 2) ≤
      ‖second‖ ^ 2 * normSq tensor := by
    calc
      _ ≤ ∑ index, ‖second‖ ^ 2 *
          ∑ column, (tensor (basis index) (basis column)) ^ 2 :=
        Finset.sum_le_sum fun index _ => hrow index
      _ = _ := by rw [normSq_eq_sum tensor basis, ← Finset.mul_sum]
  have hfirstExpansion : tensor first second =
      ∑ index, inner ℝ (basis index) first * tensor (basis index) second := by
    calc
      _ = tensor (∑ index, inner ℝ (basis index) first • basis index) second := by
        rw [basis.sum_repr' first]
      _ = _ := by simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun index => inner ℝ (basis index) first) (fun index => tensor (basis index) second)
  calc
    (tensor first second) ^ 2 ≤ ‖first‖ ^ 2 * ∑ index, (tensor (basis index) second) ^ 2 := by
      simpa only [← hfirstExpansion, basis.sum_sq_inner_right first] using hcauchy
    _ ≤ ‖first‖ ^ 2 * (‖second‖ ^ 2 * normSq tensor) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = normSq tensor * ‖first‖ ^ 2 * ‖second‖ ^ 2 := by ring

theorem apply_self_sq_le_normSq (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (axis : V) (haxis : inner ℝ axis axis = 1) :
    (tensor axis axis) ^ 2 ≤ normSq tensor := by
  have hnorm : ‖axis‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact haxis
  simpa only [hnorm, mul_one] using apply_sq_le_normSq_mul_norm_sq tensor axis axis

end MetricContraction

namespace AxialCoercivity

theorem trace_defect_identity (axial energy directional source : ℝ) :
    axial * (energy - ((1 - axial) * directional + source) ^ 2) -
        axial ^ 2 * energy + source ^ 2 =
      axial * (1 - axial) * (energy - directional ^ 2) +
        (1 - axial) * (axial * directional - source) ^ 2 := by
  ring

theorem trace_defect_lower_bound {axial lower energy directional trace source : ℝ}
    (hlower : 0 < lower) (hlowerAxial : lower ≤ axial) (hupper : axial ≤ 1)
    (hdirectional : directional ^ 2 ≤ energy)
    (htrace : trace = (1 - axial) * directional + source) :
    lower * energy - source ^ 2 / lower ≤ energy - trace ^ 2 := by
  have haxial : 0 < axial := lt_of_lt_of_le hlower hlowerAxial
  have henergy : 0 ≤ energy := (sq_nonneg directional).trans hdirectional
  have hone : 0 ≤ 1 - axial := sub_nonneg.mpr hupper
  have hfirst : 0 ≤ axial * (1 - axial) * (energy - directional ^ 2) :=
    mul_nonneg (mul_nonneg haxial.le hone) (sub_nonneg.mpr hdirectional)
  have hsecond : 0 ≤ (1 - axial) * (axial * directional - source) ^ 2 :=
    mul_nonneg hone (sq_nonneg _)
  have hweighted : axial ^ 2 * energy - source ^ 2 ≤ axial * (energy - trace ^ 2) := by
    rw [htrace]
    linarith only [trace_defect_identity axial energy directional source, hfirst, hsecond]
  have hown : axial * energy - source ^ 2 / axial ≤ energy - trace ^ 2 := by
    apply (mul_le_mul_iff_right₀ haxial).mp
    calc
      axial * (axial * energy - source ^ 2 / axial) = axial ^ 2 * energy - source ^ 2 := by
        rw [mul_sub, mul_comm axial (source ^ 2 / axial), div_mul_cancel₀ _ haxial.ne']
        ring
      _ ≤ axial * (energy - trace ^ 2) := hweighted
  have hquotient : source ^ 2 / axial ≤ source ^ 2 / lower :=
    div_le_div_of_nonneg_left (sq_nonneg _) hlower hlowerAxial
  have hcoefficient : lower * energy ≤ axial * energy :=
    mul_le_mul_of_nonneg_right hlowerAxial henergy
  linarith only [hown, hquotient, hcoefficient]

end AxialCoercivity

namespace SmoothInitialData

open Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem tensor_apply_self_sq_le_intrinsicTensorNormSq (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (point : M) (axis : SpatialTangent point)
    (haxis : data.metric.inner point axis axis = 1) :
    (tensor point axis axis) ^ 2 ≤ data.intrinsicTensorNormSq tensor point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  exact MetricContraction.apply_self_sq_le_normSq (tensor point) axis haxis

theorem hessian_laplacian_defect_lower_bound (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) (axis : SpatialTangent point)
    (axial lower source : ℝ) (haxis : data.metric.inner point axis axis = 1)
    (hlower : 0 < lower) (hlowerAxial : lower ≤ axial) (hupper : axial ≤ 1)
    (hequation : data.laplacian function point =
      (1 - axial) * data.hessianTensor function point axis axis + source) :
    lower * data.intrinsicTensorNormSq (data.hessianTensor function) point - source ^ 2 / lower ≤
      data.intrinsicTensorNormSq (data.hessianTensor function) point -
        data.laplacian function point ^ 2 := by
  exact AxialCoercivity.trace_defect_lower_bound hlower hlowerAxial hupper
    (data.tensor_apply_self_sq_le_intrinsicTensorNormSq (data.hessianTensor function) point axis haxis)
    hequation

end SmoothInitialData

end

end JSPPenrose
