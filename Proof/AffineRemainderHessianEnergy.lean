module

public import JSPPenrose.AffineErrorNormalization
public import JSPPenrose.CordesBoundedHessianEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The actual affine power remainder controls the Hessian Morrey energy of its equation. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators Topology
open EllipticPdes.Sobolev

theorem hessianSquare_sub_affine
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant : ℝ) (point : SpatialPoint) :
    hessianSquare (fun other => function other - (linear other + constant)) point =
      hessianSquare function point := by
  simp only [hessianSquare, second_partial_sub_affine_smooth function hfunction linear constant]

theorem principalValue_sub_affine
    (coefficient : TensorField) (function : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant : ℝ) (point : SpatialPoint) :
    principalValue coefficient (fun other => function other - (linear other + constant)) point =
      principalValue coefficient function point := by
  simp only [principalValue, second_partial_sub_affine_smooth function hfunction linear constant]

theorem exists_affine_remainder_hessian_energy_bound
    (matrixBound defect : ℝ) (hmatrix : 0 ≤ matrixBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1) :
    ∃ constant > (0 : ℝ),
      ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ)
        (center : SpatialPoint) (radius exponent remainderBound sourceBound : ℝ),
        0 < radius → 0 ≤ exponent → 0 ≤ remainderBound → 0 ≤ sourceBound →
        ContDiff ℝ (⊤ : ℕ∞) function →
        (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
        ContinuousOn source (closedBall center (2 * radius)) →
        (∀ point ∈ closedBall center (2 * radius), |source point| ≤ sourceBound) →
        (∀ point ∈ closedBall center (2 * radius),
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
        (∀ point ∈ closedBall center (2 * radius), ∀ row column,
          |coefficient point row column| ≤ matrixBound) →
        (∀ point ∈ closedBall center (2 * radius), principalValue coefficient function point = source point) →
      ∀ (linear : SpatialPoint →L[ℝ] ℝ) (offset : ℝ),
        (∀ point ∈ closedBall center (2 * radius),
          |function point - (linear point + offset)| ≤ remainderBound * (2 * radius) ^ (1 + exponent)) →
        (∫ point in closedBall center radius, hessianSquare function point) ≤
          constant * (sourceBound ^ 2 * radius ^ (3 : ℕ) +
            remainderBound ^ 2 * (2 : ℝ) ^ (2 + 2 * exponent) * radius ^ (1 + 2 * exponent)) := by
  obtain ⟨energyConstant, henergyConstant, henergy⟩ :=
    exists_cordes_hessian_energy_from_value_bound matrixBound defect hmatrix hdefect hdefectSmall
  let volumeFactor := 8 * (Real.pi * 4 / 3)
  let constant := energyConstant * volumeFactor
  have hconstant : 0 < constant := by dsimp only [constant, volumeFactor]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro coefficient function source center radius exponent remainderBound sourceBound
    hradius hexponent hremainderBound hsourceBound hfunction hcoefficient hsource hsourceEstimate
    hclose hentries hequation linear offset happroximation
  let remainder := fun point => function point - (linear point + offset)
  have hremainder : ContDiff ℝ (⊤ : ℕ∞) remainder :=
    hfunction.sub (linear.contDiff.add contDiff_const)
  have henergyBound := henergy coefficient remainder source center radius (2 * radius)
    (remainderBound * (2 * radius) ^ (1 + exponent)) sourceBound hradius.le (by linarith)
    (by positivity) hsourceBound hremainder hcoefficient hsource happroximation hsourceEstimate
    hclose hentries (fun point hpoint => by
      rw [principalValue_sub_affine coefficient function hfunction linear offset]
      exact hequation point hpoint)
  have hvolume : volume.real (closedBall center (2 * radius)) = volumeFactor * radius ^ (3 : ℕ) := by
    simp only [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * radius),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    dsimp only [volumeFactor]
    ring
  have hpower : radius ^ (3 : ℕ) * ((2 * radius) ^ (1 + exponent)) ^ (2 : ℕ) /
      radius ^ (4 : ℕ) = (2 : ℝ) ^ (2 + 2 * exponent) * radius ^ (1 + 2 * exponent) := by
    have hscaledPower : ((2 * radius) ^ (1 + exponent)) ^ (2 : ℕ) =
        (2 : ℝ) ^ (2 + 2 * exponent) * radius ^ (2 + 2 * exponent) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hradius.le, mul_pow,
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast hradius.le]
      have hindex : (1 + exponent) * (2 : ℕ) = (2 : ℝ) + 2 * exponent := by ring
      rw [hindex]
    rw [hscaledPower, Real.rpow_add hradius 2 (2 * exponent),
      Real.rpow_add hradius 1 (2 * exponent), Real.rpow_two, Real.rpow_one]
    field_simp [hradius.ne']
  have hscalar : energyConstant * (volumeFactor * radius ^ (3 : ℕ)) *
      (sourceBound ^ 2 + (remainderBound * (2 * radius) ^ (1 + exponent)) ^ 2 /
        (2 * radius - radius) ^ 4) =
        constant * (sourceBound ^ 2 * radius ^ (3 : ℕ) +
          remainderBound ^ 2 * (2 : ℝ) ^ (2 + 2 * exponent) * radius ^ (1 + 2 * exponent)) := by
    have hgap : 2 * radius - radius = radius := by ring
    rw [hgap, mul_pow]
    calc
      _ = constant * (sourceBound ^ 2 * radius ^ (3 : ℕ) + remainderBound ^ 2 *
          (radius ^ (3 : ℕ) * ((2 * radius) ^ (1 + exponent)) ^ 2 / radius ^ (4 : ℕ))) := by
        dsimp only [constant]
        ring
      _ = _ := by rw [hpower, mul_assoc (remainderBound ^ 2)]
  simpa only [remainder, hessianSquare_sub_affine function hfunction linear offset, hvolume, hscalar]
    using henergyBound

end

end JSPPenrose.CompactFlatHessian
