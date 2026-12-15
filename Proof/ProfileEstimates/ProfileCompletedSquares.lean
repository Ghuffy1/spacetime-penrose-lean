module

public import JSPPenrose.Quadratic

@[expose] public section

noncomputable section

namespace JSPPenrose.ClosedFloorEstimates

/-- The profile quadratic in an orthonormal frame whose first axis is the slope.
The transverse square is the norm squared of the trace-free transverse block. -/
def axialProfileEnergy
    (parameter slope transverseTrace transverseSquare mixedFirst mixedSecond normal trace
      heightNormal heightFirst heightSecond : ℝ) : ℝ :=
  let differenceNormal := normal + 2 * parameter * slope * heightNormal
  let differenceFirst := mixedFirst + parameter * slope * heightFirst
  let differenceSecond := mixedSecond + parameter * slope * heightSecond
  let differenceTrace := transverseTrace + differenceNormal
  (transverseSquare + transverseTrace ^ 2 / 2 + 2 * (differenceFirst ^ 2 + differenceSecond ^ 2) +
    differenceNormal ^ 2 - differenceTrace ^ 2) / 2 +
    2 * (slope * (differenceNormal * heightNormal + differenceFirst * heightFirst +
      differenceSecond * heightSecond) - differenceTrace * (slope * heightNormal)) +
    4 * (parameter + 1) * (heightNormal ^ 2 + heightFirst ^ 2 + heightSecond ^ 2 -
      (slope * heightNormal) ^ 2) +
    trace * (transverseTrace + normal + 2 * (parameter + 1) * (slope * heightNormal))

/-- The completed squares for the same quadratic. The height shift is
written using the response denominator, so it has no division by the slope. -/
def profileEnergySquares
    (parameter reciprocal slope transverseSquare mixedFirst mixedSecond normal trace
      heightNormal heightFirst heightSecond : ℝ) : ℝ :=
  let response := 4 + parameter * (1 - reciprocal)
  let axial := axialWeight parameter reciprocal
  transverseSquare / 2 +
    ((mixedFirst + (parameter + 1) * slope * heightFirst) ^ 2 +
      (mixedSecond + (parameter + 1) * slope * heightSecond) ^ 2) +
    (4 * (parameter + 1) - slope ^ 2) * (heightFirst ^ 2 + heightSecond ^ 2) +
    4 * (parameter + 1) * reciprocal * (heightNormal + slope * normal / response) ^ 2 +
    3 / 4 * (trace - axial / 3 * normal) ^ 2 +
    4 * reciprocal * (9 - reciprocal) / (3 * response ^ 2) * normal ^ 2

theorem axialProfileEnergy_eq_completed_squares
    (parameter reciprocal slope transverseSquare mixedFirst mixedSecond normal trace
      heightNormal heightFirst heightSecond : ℝ)
    (hparameter : 0 ≤ parameter) (hslope : slope ^ 2 = 1 - reciprocal) :
    axialProfileEnergy parameter slope (trace - axialWeight parameter reciprocal * normal)
      transverseSquare mixedFirst mixedSecond normal trace heightNormal heightFirst heightSecond =
    profileEnergySquares parameter reciprocal slope transverseSquare mixedFirst mixedSecond normal
      trace heightNormal heightFirst heightSecond := by
  have hreciprocal : reciprocal = 1 - slope ^ 2 := by linarith only [hslope]
  subst reciprocal
  have hle : 1 - slope ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hresponse := axialDenominator_pos hparameter hle
  unfold axialProfileEnergy profileEnergySquares axialWeight
  dsimp only
  field_simp [hresponse.ne']
  ring

/-- The completed squares control the full height differential, with
the inverse graph denominator in the axial component. -/
theorem profileEnergySquares_controls_height
    (parameter reciprocal slope transverseSquare mixedFirst mixedSecond normal trace
      heightNormal heightFirst heightSecond : ℝ)
    (hparameter : 0 ≤ parameter) (hreciprocal : 0 < reciprocal)
    (htransverse : 0 ≤ transverseSquare) (hslope : slope ^ 2 = 1 - reciprocal) :
    2 * (reciprocal * heightNormal ^ 2 + heightFirst ^ 2 + heightSecond ^ 2) ≤
      profileEnergySquares parameter reciprocal slope transverseSquare mixedFirst mixedSecond normal
        trace heightNormal heightFirst heightSecond := by
  have hreciprocalOne : reciprocal ≤ 1 := by linarith only [hslope, sq_nonneg slope]
  have hslopeOne : slope ^ 2 ≤ 1 := by linarith only [hslope, hreciprocal]
  let response := 4 + parameter * (1 - reciprocal)
  let shift := slope * normal / response
  let ySquare := heightFirst ^ 2 + heightSecond ^ 2
  let normalSquare := 4 * (parameter + 1) * reciprocal * (heightNormal + shift) ^ 2
  let remainder := 4 * reciprocal * (9 - reciprocal) / (3 * response ^ 2) * normal ^ 2
  have hresponse : 0 < response := axialDenominator_pos hparameter hreciprocalOne
  have htransverseHeight : 2 * ySquare ≤ (4 * (parameter + 1) - slope ^ 2) * ySquare := by
    have hcoefficient : (2 : ℝ) ≤ 4 * (parameter + 1) - slope ^ 2 := by
      linarith only [hparameter, hslopeOne]
    exact mul_le_mul_of_nonneg_right hcoefficient (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hnormal : 4 * reciprocal * (heightNormal + shift) ^ 2 ≤ normalSquare := by
    dsimp only [normalSquare]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * (parameter + 1) by linarith)
        hreciprocal.le) (sq_nonneg _)
  have htail : 4 * reciprocal * shift ^ 2 ≤ remainder := by
    have htailCoeff : (1 : ℝ) ≤ (9 - reciprocal) / 3 := by linarith
    calc
      _ = (4 * reciprocal * (normal / response) ^ 2) * slope ^ 2 := by
        dsimp only [shift]
        ring
      _ ≤ (4 * reciprocal * (normal / response) ^ 2) * ((9 - reciprocal) / 3) := by
        exact mul_le_mul_of_nonneg_left (hslopeOne.trans htailCoeff) (by positivity)
      _ = remainder := by dsimp only [remainder]; ring
  have hheightNormal : 2 * (reciprocal * heightNormal ^ 2) ≤ normalSquare + remainder := by
    have hsq := mul_nonneg hreciprocal.le (sq_nonneg (heightNormal + 2 * shift))
    nlinarith only [hsq, hnormal, htail]
  have hmixed : 0 ≤ (mixedFirst + (parameter + 1) * slope * heightFirst) ^ 2 +
      (mixedSecond + (parameter + 1) * slope * heightSecond) ^ 2 := by positivity
  have htrace : 0 ≤ (3 / 4 : ℝ) * (trace - axialWeight parameter reciprocal / 3 * normal) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  change _ ≤ transverseSquare / 2 +
    ((mixedFirst + (parameter + 1) * slope * heightFirst) ^ 2 +
      (mixedSecond + (parameter + 1) * slope * heightSecond) ^ 2) +
    (4 * (parameter + 1) - slope ^ 2) * ySquare + normalSquare +
    3 / 4 * (trace - axialWeight parameter reciprocal / 3 * normal) ^ 2 + remainder
  have hleft : 2 * (reciprocal * heightNormal ^ 2 + heightFirst ^ 2 + heightSecond ^ 2) =
      2 * (reciprocal * heightNormal ^ 2) + 2 * ySquare := by dsimp only [ySquare]; ring
  rw [hleft]
  linarith only [hheightNormal, htransverseHeight, htransverse, hmixed, htrace]

end JSPPenrose.ClosedFloorEstimates
