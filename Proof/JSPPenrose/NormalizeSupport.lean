import JSPPenrose.NormalizeSpatialCharge
import JSPPenrose.NormalizeRigidity

/-! Supporting energy along the actual charge variations and its exact affine change. -/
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


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable {f g : X → ℝ} {a : E → ℝ}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {U W : SpatialVectorField X} {p₀ : X}
local notation "I₃" => SpatialIndex


local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
variable {s : ℝ}

def supportEnergy (b : Boost) {g k : TensorField} (q : ADMCharges g k) :=
  b.γ * q.energy + ⟪-b.p,q.momentum⟫

def ExactPath (e : AsymptoticEnd X) (b : Boost) (d : SmoothInitialData X)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (path : ℝ → SmoothInitialData X → Prop) (c : ℝ) :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∃ (D₀ : SmoothInitialData X)
    (q' : ADMCharges (e.metricInCoordinates D₀) (e.tensorInCoordinates D₀)),
    path s D₀ ∧ supportEnergy b q' = supportEnergy b q + s * c

def scalarPath (d : SmoothInitialData X) (f : X → ℝ) (hf : C∞ f)
    (s : ℝ) (D₀ : SmoothInitialData X) :=
  ∃ hs : ∀ x, 0 < 1 + s * f x,
    D₀ = d.conformal (fun x => 1 + s * f x) (affineConformalFactor_smooth f hf s) hs

omit [T2Space X] in
lemma scalar_small (e : AsymptoticEnd X) (hL : 3 < L) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ x, 0 < 1 + s * endFunction e L coulomb x := by
  have hp : 0 < L := by linarith
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1)] with s hs x
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  have hh : |endFunction e L coulomb x| ≤ 1 := by
    rw [endFunction,test,lifted]
    split
    · rcases lt_or_ge ‖e.chart x‖ L with hx|hx
      · simp only [(cap_test hp).flat _ hx,sub_self,zero_mul,abs_zero,zero_le_one]
      rw [cap,sub_sub_cancel,coulomb_value (hL.le.trans hx)]
      have h := rise_range L ‖e.chart x‖
      rw [abs_mul,abs_of_nonneg h.1,abs_inv,abs_norm]
      exact (mul_le_of_le_one_right h.1 (inv_le_one_of_one_le₀ (by linarith))).trans h.2
    simp
  have h := lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg s) hh) hs
  rw [← abs_mul] at h
  linarith only [(abs_lt.mp h).1]

omit [T2Space X] in
lemma scalar_exact (hd : e.HasRequiredDecay d) (b : Boost) (q : ADMCharges 𝒈 𝒌)
    (h : Scalar e f coulomb) (hp : ∀ᶠ s : ℝ in 𝓝 0, ∀ x, 0 < 1 + s * f x) :
    ExactPath e b d q (scalarPath d f h.smooth) (b.γ * 2) := by
  filter_upwards [hp] with s hs
  obtain ⟨q',he,hm⟩ := h.charges hd q s hs
  refine ⟨_,q',⟨hs,rfl⟩,?_⟩
  rw [supportEnergy,supportEnergy,he,hm]
  ring

omit [T2Space X] in
lemma spatial_exact {A : Dyads X} (h : Dyads.Matches e d A p)
    (b : Boost) (q : ADMCharges 𝒈 𝒌) :
    ExactPath e b d q (fun s D₀ => D₀ = A.family d s) ⟪-b.p,(1/2:ℝ) • p⟫ := by
  apply Eventually.of_forall
  intro s
  obtain ⟨q',he,hm⟩ := Dyads.charges h q s
  refine ⟨_,q',rfl,?_⟩
  rw [supportEnergy,supportEnergy,he,hm,inner_add_right,real_inner_smul_right]
  ring

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
