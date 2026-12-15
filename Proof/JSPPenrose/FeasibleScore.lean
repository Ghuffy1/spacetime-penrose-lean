import JSPPenrose.FeasibleChange
import JSPPenrose.MomentFrame

/-! Dominant energy tested on directions, with normalization in the actual metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

variable {v : SpatialTangent x}

def lengthAt (d : SmoothInitialData X) (x : X) (v : SpatialTangent x) :=
  Real.sqrt (d.metric.inner x v v)

def unitAt (d : SmoothInitialData X) (x : X) (v : SpatialTangent x) :=
  (lengthAt d x v)⁻¹ • v

def score (d : SmoothInitialData X) (x : X) (v : SpatialTangent x) :=
  2 * (d.intrinsicEnergyDensity x + d.momentumCovector x (unitAt d x v))

omit [T2Space X] in
lemma length_pos (d : SmoothInitialData X) (hv : v ≠ 0) : 0 < lengthAt d x v := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  change 0 < Real.sqrt (inner ℝ v v)
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  exact norm_pos_iff.mpr hv

omit [T2Space X] in
lemma unit_sq (d : SmoothInitialData X) (hv : v ≠ 0) :
    d.metric.inner x (unitAt d x v) (unitAt d x v) = 1 := by
  have h := length_pos d hv
  have hh := Real.sq_sqrt ((Real.sqrt_pos.mp h).le)
  change lengthAt d x v ^ 2 = _ at hh
  simp only [unitAt,map_smul,smul_apply,smul_eq_mul]
  rw [← hh]
  field_simp

omit [T2Space X] in
lemma score_smul (d : SmoothInitialData X) {c : ℝ} (hc : 0 < c) (v : SpatialTangent x) :
    score d x (c • v) = score d x v := by
  have h : lengthAt d x (c • v) = c * lengthAt d x v := by
    simp only [lengthAt,map_smul,smul_apply,smul_eq_mul]
    rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  simp [score,unitAt,h,smul_smul,hc.ne']

omit [T2Space X] in
lemma score_nonneg (hd : d.intrinsicDominantEnergyAt x) (v : SpatialTangent x) :
    0 ≤ score d x v := by
  by_cases hv : v = 0
  · simpa [hv,score,unitAt] using d.intrinsicEnergyDensity_nonneg x hd
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  change Real.sqrt (‖d.momentumCovector x‖^2) ≤ d.intrinsicEnergyDensity x at hd
  rw [Real.sqrt_sq (norm_nonneg (d.momentumCovector x))] at hd
  have hh : ‖unitAt d x v‖ = 1 := by
    have he := unit_sq d hv
    change inner ℝ (unitAt d x v) (unitAt d x v) = 1 at he
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (unitAt d x v)]
  have he := (d.momentumCovector x).le_opNorm (unitAt d x v)
  rw [hh,mul_one,Real.norm_eq_abs] at he
  rw [score]
  linarith only [hd,neg_le_abs (d.momentumCovector x (unitAt d x v)),he]

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
