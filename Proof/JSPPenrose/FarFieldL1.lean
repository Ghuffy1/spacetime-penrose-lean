import JSPPenrose.FarFieldMajorant

/-! Integrability of both terms of the majorant in coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {f g : X → ℝ}
open AsymptoticEnd SmoothInitialData
local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

variable {Z : Dyads X} (h : Dyads.Matches e d Z p)
local notation "𝑫" => Z.family d

open Moments.Feasible
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "χ" => e.chart.symm
local notation "μ" => SmoothInitialData.intrinsicEnergyDensity
local notation "ν" => SmoothInitialData.intrinsicMomentumNormSq
variable {a : ℝ}

variable (A : Potential e d) (hg : Scalar e g coulomb)

local notation "J" => SmoothInitialData.intrinsicMomentumNorm

def exterior (r : ℝ) := {z : E | r < ‖z‖}

lemma exterior_meas (r : ℝ) : MeasurableSet (exterior r) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet


lemma exterior_sub (hr : e.radius ≤ r) : exterior r ⊆ e.chart.target := by
  rw [e.chart_target]
  exact fun _ h => hr.trans_lt h

lemma integrable_forcing (A : Weight e d) :
    ∀ᶠ r in atTop, IntegrableOn (A.forcing ∘ χ) (exterior r) volume := by
  obtain ⟨C,hC,hb⟩ := (Rate.value A.force₂).norm_bound
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop e.radius,far _ hb] with r h₁ hr h
  apply integrableOn_of_power_decay h₁ (by linarith [A.delta_pos] : 3 < 3+A.delta) hC.le
  · exact (A.forcing_smooth.continuous.comp_continuousOn
      (e.chart.continuousOn_symm.mono (exterior_sub hr))).aestronglyMeasurable (exterior_meas r)
  exact fun z hz => h z hz.le

variable [T2Space X]
attribute [local instance] Separation.cutMeasurable Separation.cutBorel

lemma integrable_total (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints) :
    ∀ᶠ r in atTop, IntegrableOn (total d ∘ χ) (exterior r) volume := by
  obtain ⟨R,_,_,hr⟩ := e.exists_radius_integrableOn_outerTail_iff d hd
  filter_upwards [eventually_ge_atTop R] with r h
  apply (hr r h _ (total_cont d)).mp
  exact (hi.1.norm.add hi.2).integrableOn

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
