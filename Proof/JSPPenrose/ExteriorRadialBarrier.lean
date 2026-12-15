module

public import JSPPenrose.RadialWeightLaplacian

/-!
A positive exterior barrier with the critical inverse-radius decay. Its
Euclidean Laplacian has a strictly negative leading term of order
r^(-3-delta), which can dominate faster asymptotic metric errors.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

theorem euclideanDecayWeight_lower_bound (rate : ℝ) (hrate : 0 ≤ rate)
    (point : SpatialPoint) (hpoint : 1 ≤ ‖point‖) :
    (2 : ℝ) ^ (-(rate / 2)) * ‖point‖ ^ (-rate) ≤ euclideanDecayWeight rate point := by
  have hp : 0 < ‖point‖ := lt_of_lt_of_le zero_lt_one hpoint
  have hbase : 1 + ‖point‖ ^ 2 ≤ 2 * ‖point‖ ^ 2 := by nlinarith
  calc
    _ = (2 * ‖point‖ ^ 2) ^ (-(rate / 2)) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast_mul (norm_nonneg point)]
      congr 2
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)

theorem euclideanLaplacian_eq_iteratedFDeriv {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hsmooth : ContDiffAt ℝ 2 function point) :
    euclideanLaplacian function point =
      ∑ i : SpatialIndex, iteratedFDeriv ℝ 2 function point (fun _ => spatialDirection i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact (iteratedFDeriv_two_partial hsmooth (fun _ => i)).symm

theorem euclideanLaplacian_sub {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point) :
    euclideanLaplacian (fun x => first x - second x) point =
      euclideanLaplacian first point - euclideanLaplacian second point := by
  rw [euclideanLaplacian_eq_iteratedFDeriv (hfirst.sub hsecond),
    euclideanLaplacian_eq_iteratedFDeriv hfirst, euclideanLaplacian_eq_iteratedFDeriv hsecond,
    show (fun x => first x - second x) = first - second from rfl,
    iteratedFDeriv_sub_apply hfirst hsecond]
  simp only [sub_apply, Finset.sum_sub_distrib]

def exteriorRadialBarrier (exponent : ℝ) (point : SpatialPoint) : ℝ :=
  euclideanDecayWeight 1 point - euclideanDecayWeight (1 + exponent) point

theorem exteriorRadialBarrier_contDiff (exponent : ℝ) :
    ContDiff ℝ ∞ (exteriorRadialBarrier exponent) :=
  (euclideanDecayWeight_contDiff 1).sub (euclideanDecayWeight_contDiff (1 + exponent))

theorem exteriorRadialBarrier_pos (exponent : ℝ) (hexponent : 0 < exponent)
    (point : SpatialPoint) (hpoint : point ≠ 0) :
    0 < exteriorRadialBarrier exponent point := by
  apply sub_pos.mpr
  apply Real.rpow_lt_rpow_of_exponent_lt
  · have hnorm : 0 < ‖point‖ := norm_pos_iff.mpr hpoint
    nlinarith
  · linarith

theorem exteriorRadialBarrier_derivativeDecay (exponent : ℝ) (hexponent : 0 ≤ exponent) :
    DerivativeDecay 2 1 (exteriorRadialBarrier exponent) := by
  have hfirst := euclideanDecayWeight_derivativeDecay 1 (by norm_num)
  have hsecond := (euclideanDecayWeight_derivativeDecay (1 + exponent) (by linarith)).mono_rate
    (show 1 ≤ 1 + exponent by linarith)
  have hnegative := hsecond.const_smul (-1) 0
    (fun point _ => (euclideanDecayWeight_contDiff (1 + exponent)).contDiffAt.of_le (by simp))
  have hsum := hfirst.add hnegative 0
    (fun point _ => (euclideanDecayWeight_contDiff 1).contDiffAt.of_le (by simp))
    (fun point _ => ((euclideanDecayWeight_contDiff (1 + exponent)).const_smul (-1)).contDiffAt.of_le
      (by simp))
  have hequal : (euclideanDecayWeight 1 +
      fun point => (-1 : ℝ) • euclideanDecayWeight (1 + exponent) point) =
      exteriorRadialBarrier exponent := by
    funext point
    change euclideanDecayWeight 1 point + (-1 : ℝ) * euclideanDecayWeight (1 + exponent) point = _
    simp only [exteriorRadialBarrier, neg_one_mul, sub_eq_add_neg]
  rw [hequal] at hsum
  exact hsum

theorem exteriorRadialBarrier_laplacian_bound (exponent : ℝ) (hexponent : 0 < exponent) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      ∀ point : SpatialPoint, radius < ‖point‖ →
        euclideanLaplacian (exteriorRadialBarrier exponent) point ≤
          -constant * ‖point‖ ^ (-(3 + exponent)) := by
  let coefficient := exponent * (1 + exponent) / 2
  let constant := coefficient * (2 : ℝ) ^ (-((5 + exponent) / 2))
  have hcoefficient : 0 < coefficient := by dsimp [coefficient]; positivity
  have hconstant : 0 < constant := by dsimp [constant]; positivity
  refine ⟨constant, hconstant, max 1 (6 / exponent), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro point hpoint
  have hone : 1 < ‖point‖ := (le_max_left _ _).trans_lt hpoint
  have hp : 0 < ‖point‖ := zero_lt_one.trans hone
  have hlarge : 6 ≤ exponent * ‖point‖ ^ 2 := by
    have hlinear : 6 < ‖point‖ * exponent :=
      (div_lt_iff₀ hexponent).mp ((le_max_right _ _).trans_lt hpoint)
    have hquad : 0 ≤ exponent * (‖point‖ ^ 2 - ‖point‖) :=
      mul_nonneg hexponent.le (by nlinarith)
    nlinarith
  have hfirst : ContDiffAt ℝ 2 (euclideanDecayWeight 1) point :=
    (euclideanDecayWeight_contDiff 1).contDiffAt.of_le (by simp)
  have hsecond : ContDiffAt ℝ 2 (euclideanDecayWeight (1 + exponent)) point :=
    (euclideanDecayWeight_contDiff (1 + exponent)).contDiffAt.of_le (by simp)
  have hweight := euclideanDecayWeight_lower_bound (5 + exponent) (by linarith) point hone.le
  have hpower : ‖point‖ ^ (-(5 + exponent)) * ‖point‖ ^ 2 =
      ‖point‖ ^ (-(3 + exponent)) := by
    calc
      _ = ‖point‖ ^ (-(5 + exponent) + 2) := by rw [Real.rpow_add hp, Real.rpow_two]
      _ = _ := by congr 1; ring
  change euclideanLaplacian (fun x => euclideanDecayWeight 1 x -
    euclideanDecayWeight (1 + exponent) x) point ≤ _
  rw [euclideanLaplacian_sub hfirst hsecond, euclideanDecayWeight_laplacian_one,
    euclideanDecayWeight_laplacian]
  rw [show 1 + exponent + 4 = 5 + exponent by ring]
  calc
    _ ≤ -coefficient * (euclideanDecayWeight (5 + exponent) point * ‖point‖ ^ 2) := by
      have hpositive := euclideanDecayWeight_pos (5 + exponent) point
      have hterm : 0 ≤ euclideanDecayWeight (5 + exponent) point *
          (exponent * ‖point‖ ^ 2 - 6) := mul_nonneg hpositive.le (by linarith)
      have hbase := euclideanDecayWeight_pos 5 point
      dsimp only [coefficient]
      nlinarith
    _ ≤ -coefficient *
        ((2 : ℝ) ^ (-((5 + exponent) / 2)) * ‖point‖ ^ (-(5 + exponent)) * ‖point‖ ^ 2) := by
      exact mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_right hweight (sq_nonneg _)) (neg_nonpos.mpr hcoefficient.le)
    _ = _ := by
      rw [mul_assoc ((2 : ℝ) ^ (-((5 + exponent) / 2))), hpower]
      dsimp only [constant]
      ring

theorem DerivativeDecay.eventually_norm_le_rpow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {function : SpatialPoint → F} {fastRate slowRate : ℝ}
    (hdecay : DerivativeDecay 0 fastRate function) (hrates : slowRate < fastRate)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ radius > (0 : ℝ), ∀ point : SpatialPoint, radius < ‖point‖ →
      ‖function point‖ ≤ epsilon * ‖point‖ ^ (-slowRate) := by
  obtain ⟨constant, _, oldRadius, holdRadius, hbound⟩ := hdecay
  have hlimit : Tendsto (fun radius : ℝ => constant * radius ^ (-(fastRate - slowRate)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hrates)).const_mul constant
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp (hlimit.eventually_lt_const hepsilon)
  let radius := max oldRadius (max 1 threshold)
  refine ⟨radius, holdRadius.trans_le (le_max_left _ _), ?_⟩
  intro point hpoint
  have hp : 0 < ‖point‖ := (holdRadius.trans_le (le_max_left _ _)).trans hpoint
  have hsmall := hthreshold ‖point‖
    (((le_max_right 1 threshold).trans (le_max_right oldRadius (max 1 threshold))).trans hpoint.le)
  have hvalue : ‖function point‖ ≤ constant * ‖point‖ ^ (-fastRate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hbound 0 (by norm_num) point ((le_max_left _ _).trans_lt hpoint)
  calc
    _ ≤ constant * ‖point‖ ^ (-fastRate) := hvalue
    _ = (constant * ‖point‖ ^ (-(fastRate - slowRate))) * ‖point‖ ^ (-slowRate) := by
      rw [mul_assoc, ← Real.rpow_add hp]
      congr 1
      congr 1
      ring
    _ ≤ epsilon * ‖point‖ ^ (-slowRate) :=
      mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg (norm_nonneg point) _)

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_exterior_radial_laplacian_barrier (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (maximumExponent : ℝ) (hmaximum : 0 < maximumExponent) :
    ∃ exponent > (0 : ℝ), exponent < maximumExponent ∧ exponent < 1 ∧
      ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
        ∀ point : SpatialPoint, radius < ‖point‖ →
          0 < exteriorRadialBarrier exponent point ∧
          coordinateLaplacian (endChart.metricInCoordinates data)
              (exteriorRadialBarrier exponent) point ≤
            -constant * ‖point‖ ^ (-(3 + exponent)) := by
  obtain ⟨metricRate, hmetricRate, hcomparison⟩ :=
    endChart.exists_laplacian_comparison_rate data hdecay
  let exponent := min (metricRate / 2) (min (maximumExponent / 2) (1 / 2))
  have hmetricPositive : 0 < metricRate := by linarith
  have hexponent : 0 < exponent := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hsmallMetric : exponent < metricRate := (min_le_left _ _).trans_lt (by linarith)
  have hsmallMaximum : exponent < maximumExponent :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hsmallOne : exponent < 1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨constant, hc, flatRadius, hflatRadius, hflat⟩ :=
    exteriorRadialBarrier_laplacian_bound exponent hexponent
  have herror := hcomparison (exteriorRadialBarrier exponent) 1
    (fun point _ => (exteriorRadialBarrier_contDiff exponent).contDiffAt.of_le (by simp))
    (exteriorRadialBarrier_derivativeDecay exponent hexponent.le)
  obtain ⟨errorRadius, herrorRadius, herrorBound⟩ :=
    herror.eventually_norm_le_rpow (show 3 + exponent < metricRate + 1 + 2 by linarith)
      (constant / 2) (by positivity)
  let radius := max endChart.radius (max flatRadius errorRadius)
  refine ⟨exponent, hexponent, hsmallMaximum, hsmallOne, constant / 2, by positivity,
    radius, endChart.radius_pos.trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro point hpoint
  have hflatPoint : flatRadius < ‖point‖ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hpoint
  have herrorPoint : errorRadius < ‖point‖ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hpoint
  have hnonzero : point ≠ 0 := norm_pos_iff.mp (hflatRadius.trans hflatPoint)
  refine ⟨exteriorRadialBarrier_pos exponent hexponent point hnonzero, ?_⟩
  have hnorm := herrorBound point herrorPoint
  have habs := le_abs_self (coordinateLaplacian (endChart.metricInCoordinates data)
    (exteriorRadialBarrier exponent) point - euclideanLaplacian (exteriorRadialBarrier exponent) point)
  rw [Real.norm_eq_abs] at hnorm
  have hflatBound := hflat point hflatPoint
  nlinarith

end AsymptoticEnd

end

end JSPPenrose
