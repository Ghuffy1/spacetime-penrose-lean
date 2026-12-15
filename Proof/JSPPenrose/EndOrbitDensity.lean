import JSPPenrose.EndDensityRate
import JSPPenrose.EndNormalFlux

/-! The covariant coefficient sending the boosted electric density to the lapse differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

open RestCorrection
variable {u : ℝ} {v : E} {m : ℝ}

namespace StationaryEnd
variable (A : StationaryEnd e R u v) (hm : 0 < m)

local notation "J" => axesMap (stationaryBoost A hm)

local notation "C" => AsymptoticEnd.toSmoothCoordinateChart e


def factor (z : E) := (u * A.profile hm z) /
    ((C).volumeDensity d ((J).symm z) * R.u (e.chart.symm ((J).symm z)))

def unweighted (z : E) := transport (J).symm.toContinuousLinearMap
    (orbitForm (state e R ((J).symm z)))

def coefficient (z : E) := A.factor hm z • A.unweighted hm z

lemma factor_rate : Falloff (A.factor hm) 1 := by
  have hs := ((constant_rate u).mul (A.profile_rate hm)).div
    (((density_rates A.decay).pre (J).symm).mul (A.lapse.pre (J).symm))
      (mul_ne_zero one_ne_zero A.time.ne')
  rw [one_mul,mul_one,div_self A.time.ne'] at hs
  exact hs

lemma unweighted_rate : Falloff (A.unweighted hm) (euclidean E) := by
  have h := A.original.comp (smooth_orbit (by rw [A.normalized]; norm_num))
  have hs := (h.pre (J).symm).comp (transport (J).symm.toContinuousLinearMap).contDiff.contDiffAt
  rw [stationary_metric A hm] at hs
  exact hs

lemma coefficient_rate : Falloff (A.coefficient hm) (euclidean E) := by
  have h := (A.factor_rate hm).smul (A.unweighted_rate hm)
  rw [one_smul] at h
  exact h

lemma profile_smooth : ∀ᶠ z in cocompact E, ContDiffAt ℝ ∞ (A.profile hm) z := by
  have ht := tends_axes (J).symm
  filter_upwards [ht.eventually (far_target e),
    (A.norm.limit.comp ht).eventually_const_lt zero_lt_one] with z hz h'
  have hd := (R.regular _).comp ((J).symm z)
    (e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds hz))
  exact ((contMDiffAt_iff_contDiffAt.mp hd).comp z
    (J).symm.contDiff.contDiffAt).sqrt h'.ne'

end StationaryEnd
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
