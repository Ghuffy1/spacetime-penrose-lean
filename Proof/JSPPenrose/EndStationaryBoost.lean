import JSPPenrose.TwistOriginalDecay
import JSPPenrose.PlanePatch

/-! The stationary end has a canonical spatial boost, with the exact determinant and metric pullback. -/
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

def axesMap (b : Boost) : E ≃L[ℝ] E :=
  let h := LinearMap.ker_eq_bot.mpr (show Function.Injective b.spatial.toLinearMap from
    b.spatial_injective)
  ContinuousLinearEquiv.ofBijective b.spatial h
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (rfl : Module.finrank ℝ E = Module.finrank ℝ E)).mp b.spatial_injective))

lemma axesMap_det (b : Boost) : (axesMap b).toLinearEquiv.toLinearMap.det = b.γ :=
  b.determinant

def stationaryBoost (A : StationaryEnd e R u v) (hm : 0 < m) : Boost :=
  ⟨m,u,v,hm,A.time,by linarith [A.unit]⟩

def orbitForm (p : State) : Form E :=
  p.1 + (p.1 p.2.2).smulRight (ratio p)

lemma orbitForm_apply (p : State) (w z : E) : orbitForm p w z =
    p.1 w z + p.1 p.2.2 w * p.1 p.2.2 z / gap p := by
  rw [orbitForm,ratio,add_apply,smulRight_apply,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

lemma stationary_metric (A : StationaryEnd e R u v) (hm : 0 < m) :
    transport (axesMap (stationaryBoost A hm)).symm.toContinuousLinearMap
      (orbitForm (euclidean E,u,v)) = euclidean E := by
  let B := stationaryBoost A hm
  let J := axesMap B
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro z
  rw [transport_apply,orbitForm_apply,A.normalized,div_one]
  have h := B.spatial_inner (J.symm w) (J.symm z)
  change inner ℝ (J (J.symm w)) (J (J.symm z)) = _ at h
  rw [J.apply_symm_apply,J.apply_symm_apply] at h
  exact h.symm

lemma smooth_orbit {p : State} (h : gap p ≠ 0) : ContDiffAt ℝ 1 orbitForm p := by
  have hg : ContDiff ℝ 1 (fun p : State => p.1) := contDiff_fst
  have hv : ContDiff ℝ 1 (fun p : State => p.2.2) := contDiff_snd.comp contDiff_snd
  exact hg.contDiffAt.add ((hg.clm_apply hv).contDiffAt.smulRight (smooth_ratio h))

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
