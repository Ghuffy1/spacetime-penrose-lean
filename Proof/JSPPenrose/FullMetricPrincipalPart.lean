import JSPPenrose.SeamJetBasics
import JSPPenrose.CoordinateCurvatureJets

/-!
The principal scalar-curvature coefficient for an arbitrary symmetric
coordinate metric under a normal second-jet perturbation. Mixed metric
components are retained. At a Gaussian seam the coefficient is the negative
tangential trace of the metric derivative jump.
-/

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

def metricConnectionSecondPart (metric : CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor)
    (direction upper first second : SpatialIndex) : ℝ :=
  (∑ lower, metric⁻¹ upper lower *
    (secondJet direction first lower second + secondJet direction second first lower -
      secondJet direction lower first second)) / 2

def metricScalarSecondPart (metric : CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor) : ℝ :=
  ∑ first, ∑ second, metric⁻¹ first second *
    (∑ upper, (metricConnectionSecondPart metric secondJet upper upper first second -
      metricConnectionSecondPart metric secondJet second upper first upper))

theorem metricChristoffelDerivativeJet_add_second (metric : CovariantTensor)
    (firstJet : SpatialIndex → CovariantTensor)
    (secondJet extra : SpatialIndex → SpatialIndex → CovariantTensor)
    (direction upper first second : SpatialIndex) :
    metricChristoffelDerivativeJet metric firstJet
        (fun a b => secondJet a b + extra a b) direction upper first second =
      metricChristoffelDerivativeJet metric firstJet secondJet direction upper first second +
        metricConnectionSecondPart metric extra direction upper first second := by
  unfold metricChristoffelDerivativeJet metricConnectionSecondPart
  rw [← add_div, ← Finset.sum_add_distrib]
  refine congrArg (fun r : ℝ => r/2) ?_
  apply Finset.sum_congr rfl
  intro lower _
  simp only [Matrix.add_apply]
  ring

theorem metricScalarCurvatureJet_add_second (metric : CovariantTensor)
    (firstJet : SpatialIndex → CovariantTensor)
    (secondJet extra : SpatialIndex → SpatialIndex → CovariantTensor) :
    metricScalarCurvatureJet metric firstJet (fun a b => secondJet a b + extra a b) =
      metricScalarCurvatureJet metric firstJet secondJet + metricScalarSecondPart metric extra := by
  have hricci (first second : SpatialIndex) :
      metricRicciJet metric firstJet (fun a b => secondJet a b + extra a b) first second =
        metricRicciJet metric firstJet secondJet first second +
          (∑ upper, (metricConnectionSecondPart metric extra upper upper first second -
            metricConnectionSecondPart metric extra second upper first upper)) := by
    unfold metricRicciJet
    simp only [metricChristoffelDerivativeJet_add_second]
    have hterm (upper : SpatialIndex) :
        (metricChristoffelDerivativeJet metric firstJet secondJet upper upper first second +
          metricConnectionSecondPart metric extra upper upper first second) -
        (metricChristoffelDerivativeJet metric firstJet secondJet second upper first upper +
          metricConnectionSecondPart metric extra second upper first upper) =
        (metricChristoffelDerivativeJet metric firstJet secondJet upper upper first second -
          metricChristoffelDerivativeJet metric firstJet secondJet second upper first upper) +
        (metricConnectionSecondPart metric extra upper upper first second -
          metricConnectionSecondPart metric extra second upper first upper) := by ring
    simp only [hterm, Finset.sum_add_distrib]
    ring
  unfold metricScalarCurvatureJet metricScalarSecondPart
  simp only [hricci, mul_add, Finset.sum_add_distrib]

def normalSecondJet (difference : CovariantTensor) (coefficient : ℝ)
    (first second : SpatialIndex) : CovariantTensor :=
  (coefficient * (spatialDirection first) 0 * (spatialDirection second) 0) • difference

def fullNormalTrace (metric difference : CovariantTensor) : ℝ :=
  ∑ first, ∑ second,
    (metric⁻¹ 0 0 * metric⁻¹ first second - metric⁻¹ 0 first * metric⁻¹ 0 second) *
      difference first second

theorem metricScalarSecondPart_normal (metric difference : CovariantTensor)
    (hmetric : metric.IsSymm) (coefficient : ℝ) :
    metricScalarSecondPart metric (normalSecondJet difference coefficient) =
      -coefficient * fullNormalTrace metric difference := by
  have h10 := hmetric.inv.apply (0 : SpatialIndex) (1 : SpatialIndex)
  have h20 := hmetric.inv.apply (0 : SpatialIndex) (2 : SpatialIndex)
  have h21 := hmetric.inv.apply (1 : SpatialIndex) (2 : SpatialIndex)
  simp only [metricScalarSecondPart, metricConnectionSecondPart, normalSecondJet, fullNormalTrace,
    Fin.sum_univ_succ, spatialDirection, PiLp.single_apply, Fin.sum_univ_zero,
    Matrix.smul_apply, smul_eq_mul]
  norm_num
  simp only [h10, h20, h21]
  ring

theorem metricScalarCurvatureJet_normal_second (metric : CovariantTensor)
    (hmetric : metric.IsSymm) (firstJet : SpatialIndex → CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor)
    (difference : CovariantTensor) (coefficient : ℝ) :
    metricScalarCurvatureJet metric firstJet
        (fun first second => secondJet first second + normalSecondJet difference coefficient first second) =
      metricScalarCurvatureJet metric firstJet secondJet - coefficient * fullNormalTrace metric difference := by
  rw [metricScalarCurvatureJet_add_second, metricScalarSecondPart_normal metric difference hmetric]
  ring

theorem fullNormalTrace_at_gaussian_seam (leaf : LeafMatrix) (hleaf : leaf.det ≠ 0)
    (difference : CovariantTensor) :
    fullNormalTrace (blockTensor 1 0 leaf) difference =
      gaussianNormalTrace leaf (fun first second => difference first.succ second.succ) := by
  have hinverse : (blockTensor 1 0 leaf)⁻¹ = blockTensor 1 0 leaf⁻¹ := by
    simpa only [one_pow, inv_one, blockMetric, blockInverse] using
      blockMetric_inverse (fun _ => (1 : ℝ)) (fun _ => leaf) 0 one_ne_zero hleaf
  simp only [fullNormalTrace, hinverse, gaussianNormalTrace, Fin.sum_univ_succ,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero, blockTensor_succ_succ,
    Pi.zero_apply, one_mul, zero_mul, mul_zero, sub_self, sub_zero, zero_add, Fin.sum_univ_zero]

end

end JSPPenrose.CollarCoordinates
