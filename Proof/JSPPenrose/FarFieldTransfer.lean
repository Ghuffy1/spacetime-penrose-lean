import JSPPenrose.FarFieldL1

/-! Transfer an integrable coordinate bound to the global intrinsic constraints. -/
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

variable [T2Space X] [ConnectedSpace X]
attribute [local instance] Separation.cutMeasurable Separation.cutBorel

lemma integrable_transfer (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (B : E → ℝ) (hi : ∀ᶠ r in atTop, IntegrableOn B (exterior r) volume)
    (hb : ∀ᶠ z in 𝓕, total d (χ z) ≤ B z) :
    d.HasIntegrableConstraints := by
  obtain ⟨R,_,he,ht⟩ := e.exists_radius_integrableOn_outerTail_iff d hd
  obtain ⟨r,hr,h₁,h₂⟩ := ((eventually_ge_atTop R).and (hi.and (far _ hb))).exists
  have hcompact := e.isCompact_compl_outerTail d hd hc (he.trans hr)
  have sub := exterior_sub (he.trans hr)
  have trans (f : X → ℝ) (hf : Continuous f) (h : ∀ y, ‖f y‖ ≤ total d y) :
      Integrable f d.volume := by
    apply (d.continuous_integrable_iff_compl_compact hf hcompact).mpr
    rw [compl_compl]
    apply (ht r hr f hf).mpr
    apply h₁.mono' ((hf.comp_continuousOn (e.chart.continuousOn_symm.mono sub)).aestronglyMeasurable
      (exterior_meas r))
    apply ae_restrict_of_forall_mem (exterior_meas r)
    exact fun z hz => (h _).trans (h₂ z (show r < ‖z‖ from hz).le)
  refine ⟨trans _ d.intrinsicEnergyDensity_smooth.continuous
    (fun y => le_add_of_nonneg_right (d.intrinsicMomentumNorm_nonneg y)),
    trans _ d.intrinsicMomentumNorm_continuous ?_⟩
  intro y
  rw [Real.norm_of_nonneg (d.intrinsicMomentumNorm_nonneg y)]
  exact le_add_of_nonneg_left (norm_nonneg _)

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
