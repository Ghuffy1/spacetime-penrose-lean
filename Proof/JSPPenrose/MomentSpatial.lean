import JSPPenrose.MomentPrincipal

/-! The conformal subtraction also cancels the derivative of the metric trace in the spatial coefficient. -/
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

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


open MetricTest

def tensorPair (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  d.secondFundamentalForm x (V x) (W x)

def space₀ (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  (2:ℝ) • transport d V W x + (2:ℝ) • δ (tensorPair d V W) x -
  (2:ℝ) • d.secondFundamentalForm x (drift d V W x) +
  (2 * pair d V W x) • d.momentumCovector x - MetricTest.frame d V W x

def space₁ (d : SmoothInitialData X) (V W : SpatialVectorField X) (g : X → ℝ) (x : X) :=
  (2 * tensorPair d V W x) • δ g x -
    (2:ℝ) • (dir W g x • d.secondFundamentalForm x (V x) +
      dir V g x • d.secondFundamentalForm x (W x))

lemma space₀_reg (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    smoothCovector (space₀ d V W) := by
  intro U hu
  have hj : smoothCovector d.momentumCovector := fun Z hz x => d.momentumCovector_smoothAt (hz x)
  have hl : C∞ (fun x => MetricTest.frame d V W x (U x)) :=
    ((hj W k).mul (pair_reg d h hu)).add ((hj V h).mul (pair_reg d k hu))
  have hg : C∞ (tensorPair d V W) := reg_tensor d h k
  exact ((((contMDiff_const.mul (reg_transport d h k U hu)).add
    (contMDiff_const.mul (dir_reg hu hg))).sub
      (contMDiff_const.mul (reg_tensor d (drift_reg d h k) hu))).add
        ((contMDiff_const.mul (pair_reg d h k)).mul (hj U hu))).sub hl

omit [T2Space X] in
lemma space₁_reg (d : SmoothInitialData X) (h : Regular V) (k : Regular W) (hg : C∞ g) :
    smoothCovector (space₁ d V W g) := by
  intro U hu
  exact ((contMDiff_const.mul (reg_tensor d h k)).mul (dir_reg hu hg)).sub
    (contMDiff_const.mul (((dir_reg k hg).mul (reg_tensor d h hu)).add
      ((dir_reg h hg).mul (reg_tensor d k hu))))

omit [T2Space X] in
lemma space_split (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W)
    (x : X) (v : SpatialTangent x) :
    space d f V W x v = confSpace d (traceG d f V W) x v +
      f x * space₀ d V W x v + space₁ d V W f x v := by
  have ht : C∞ (tensorPair d V W) := reg_tensor d h k
  have he : traceK d f V W = ((fun _ : X => (2:ℝ)) * f) * tensorPair d V W := rfl
  rw [MetricTest.space,split_A,he,mvfderiv_mul
    (mdifferentiableAt_const.mul ((hf x).mdifferentiableAt (by simp)))
    ((ht x).mdifferentiableAt (by simp)),
    mvfderiv_mul mdifferentiableAt_const ((hf x).mdifferentiableAt (by simp)),mvfderiv_const]
  simp only [space₀,space₁,confSpace,traceG,sub_apply,add_apply,smul_apply,
    Pi.add_apply,Pi.smul_apply',Pi.mul_apply,map_add,map_smul,smul_eq_mul,zero_apply]
  ring

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
