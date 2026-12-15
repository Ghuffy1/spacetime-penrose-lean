import JSPPenrose.DirectionsConformalResponse

/-! Globally positive extensions of affine conformal factors with bounded coefficient. -/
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

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

local notation "∇" => d.covariantDerivative
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)
variable (H : MetricJet d D A)

local notation "C" => gamma D
local notation "P₁" => dop d A

variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}
  {L : Operator X} {T : SpatialVectorField X}
local notation "trA" => Dust.trace A

variable {M₁ : ℝ → Operator X} {r : SpatialVectorField X → SpatialVectorField X}

local notation "S" => shape d
local notation "K" => d.secondFundamentalForm
local notation "τ" => tau d
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "𝒟" => d.secondFundamentalDerivative
local notation "𝑡" => Dust.trace L

local notation "𝑅" => shapeRate d A L
local notation "𝑠" => Dust.traceShape d A
variable (G₁ : TensorJet d D A L)

local notation "𝑗" => d.momentumCovector

namespace Directions
variable {A' L' : Operator X} {T' : SpatialVectorField X}
  {p p' : Slots d → ℝ} {c₁ : ℝ}

namespace Conformal

open scoped Classical
/-- The parameter is unchanged wherever the affine conformal factor is positive. -/
def parameter (f : X → ℝ) (t : ℝ) : ℝ := if ∀ y, 0 < 1 + t * f y then t else 0

def factor (f : X → ℝ) (t : ℝ) (y : X) := 1 + parameter f t * f y

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X]

section
omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]

lemma param_zero (f : X → ℝ) : parameter f 0 = 0 := by simp [parameter]

lemma factor_zero (f : X → ℝ) (x : X) : factor f 0 x = 1 := by
  simp [factor,param_zero]

lemma factor_pos (f : X → ℝ) (t : ℝ) (x : X) : 0 < factor f t x := by
  unfold factor parameter
  split_ifs with h
  · exact h x
  simp

end

lemma factor_smooth (hf : C∞ f) (t : ℝ) : C∞ (factor f t) :=
  contMDiff_const.add (contMDiff_const.mul hf)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] in
lemma small (hb : Bdd f) :
    ∀ᶠ t in 𝓝 (0:ℝ), parameter f t = t ∧ ∀ x, |t * f x| < 1/2 := by
  obtain ⟨M,hM⟩ := hb
  have h : Tendsto (fun t : ℝ => |t| * M) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs.mul_const M
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have hu : ∀ x, |t * f x| < 1/2 := fun x => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)).trans_lt ht
  exact ⟨ite_eq_left (fun x => by linarith only [(abs_lt.mp (hu x)).1]),hu⟩

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
