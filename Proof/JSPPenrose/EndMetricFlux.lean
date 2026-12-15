import JSPPenrose.EndOrbitDensity
import JSPPenrose.EndProjectedForm

/-! The stationary electric density is the gradient of the normalized lapse in the weighted orbit metric. -/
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
variable {z : E}

lemma profile_derivative (hy : (J).symm z ∈ e.chart.target)
    (hn : 0 < R.N (e.chart.symm ((J).symm z))) (w : E) :
    fderiv ℝ (A.profile hm) z w =
      (1 / (2*A.profile hm z)) * fderiv ℝ (R.N ∘ e.chart.symm) ((J).symm z) ((J).symm w) := by
  have hd : DifferentiableAt ℝ (R.N ∘ e.chart.symm) ((J).symm z) := by
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    exact contMDiffAt_iff_contDiffAt.mp ((R.regular _).comp _
      (e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds hy)))
  have hg := (hd.hasFDerivAt.comp z (J).symm.hasFDerivAt).sqrt hn.ne'
  exact DFunLike.congr_fun hg.fderiv w

lemma weighted_gradient (H : Equations R) (hy : (J).symm z ∈ e.chart.target)
    (hn : 0 < R.N (e.chart.symm ((J).symm z)))
    (hu : 0 < R.u (e.chart.symm ((J).symm z)))
    (hz : Vanishes R (e.chart.symm ((J).symm z))) :
    A.coefficient hm z (A.outflow hm z) = fderiv ℝ (A.profile hm) z := by
  apply ContinuousLinearMap.ext
  intro w
  rw [profile_derivative A hm hy hn,coefficient,smul_apply,smul_apply,smul_eq_mul,
    unweighted,transport_apply,outflow,densityPush]
  change A.factor hm z * orbitForm (state e R ((J).symm z))
    ((J).symm (u⁻¹ • J (rawFlux e R ((J).symm z)))) ((J).symm w) = _
  rw [map_smul,(J).symm_apply_apply,rawFlux,map_smul,map_smul,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,orbit_electric H hz hn hy,factor]
  have hd := (C).volumeDensity_pos d hy
  have ht := A.time
  have hp : 0 < A.profile hm z := Real.sqrt_pos.mpr hn
  have he : (A.profile hm z)^2 = R.N (e.chart.symm ((J).symm z)) := Real.sq_sqrt hn.le
  field_simp
  ring_nf
  rw [he,mul_comm]

end StationaryEnd
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
