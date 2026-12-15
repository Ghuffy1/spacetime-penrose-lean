import JSPPenrose.EndAdaptedRates

/-! The two remaining end limits are properties of the original normalized Killing norm. -/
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

def profile (z : E) := Real.sqrt (R.N (e.chart.symm ((J).symm z)))

lemma profile_rate : Falloff (A.profile hm) 1 := by
  have h := (A.norm.pre (J).symm).comp
    (show ContDiffAt ℝ 1 Real.sqrt 1 from Real.contDiffAt_sqrt (by norm_num))
  rw [Real.sqrt_one] at h
  exact h

structure Leading : Prop where
  coeff : Tendsto (fun z : E => ‖z‖ * (1-A.profile hm z)) (cocompact E) (𝓝 m)
  gradient : Tendsto (fun z : E => ‖z‖ ^ 2 * ‖fderiv ℝ (A.profile hm) z‖) (cocompact E) (𝓝 m)

end StationaryEnd
end Robinson.Twist

namespace Robinson.Restriction

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}

open Patch.Chart Twist


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 155000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Static M} {S : Slice P} {i : M → X}
  (O : Restriction S R i)



open Develop
variable {e : AsymptoticEnd X} {m u : ℝ} {v : E}
  (A : StationaryEnd e R u v) (hm : 0 < m)

local notation "J" => axesMap (stationaryBoost A hm)
local notation "D" => O.adapted e.toSmoothCoordinateChart J

lemma adapted_lapse (hz : z ∈ (D).chart.target) :
    A.profile hm z = P.L ((D).chart.symm z) := by
  rw [StationaryEnd.profile]
  change Real.sqrt (R.N (e.toSmoothCoordinateChart.chart.symm ((J).symm z))) = _
  rw [← O.adapted_inverse _ _ hz,O.norm,Static.s,Real.sqrt_sq (P.positive _).le]

variable [T2Space X] [ConnectedSpace X]

lemma adapted_escape : Tendsto (D).chart (comap i (cocompact X)) (cocompact E) :=
  (tends_axes J).comp (A.toEnd.escape.comp tendsto_comap)

def endData (hfar : ∀ᶠ x in cocompact X, x ∈ Set.range i) (h : A.Leading hm) : Static.EndData P m (comap i (cocompact X)) := by
  have ht := O.adapted_escape A hm
  have hs : ∀ᶠ y in comap i (cocompact X), y ∈ (D).chart.source := by
    filter_upwards [tendsto_comap (f := i) |>.eventually (End.cover e)] with y hy
    exact (O.adapted_source _ _ _).mpr hy
  have hmetric := O.static_rates A hm hfar
  refine ⟨D,hs,tendsto_norm_cocompact_atTop.comp ht,?_,?_,
    hmetric.limit.comp ht,hmetric.linear.comp ht⟩
  · apply (h.coeff.comp ht).congr'
    filter_upwards [hs] with y hy
    simp only [Function.comp_apply,O.adapted_lapse A hm ((D).chart.map_source hy),
      (D).chart.left_inv hy,Static.lengthAt]
  apply (h.gradient.comp ht).congr'
  filter_upwards [hs] with y hy
  have he : A.profile hm =ᶠ[𝓝 ((D).chart y)] P.L ∘ (D).chart.symm := by
    filter_upwards [(D).chart.open_target.mem_nhds ((D).chart.map_source hy)] with z hz
    exact O.adapted_lapse A hm hz
  simp only [Function.comp_apply,he.fderiv_eq,Static.lengthAt]

end Robinson.Restriction

end JSPPenrose.FixedProfileJet.ExhaustionData
