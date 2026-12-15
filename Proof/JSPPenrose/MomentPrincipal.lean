import JSPPenrose.MomentShiftLaw

/-! Scalar principal and lower terms after subtracting the conformal variation. -/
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

def drift (d : SmoothInitialData X) (V W : SpatialVectorField X) :=
  rawDiv d V W + rawDiv d W V

def time₀ (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  d.vectorDivergence (drift d V W) x + 2 * algebraic d V W x

def time₁ (d : SmoothInitialData X) (V W : SpatialVectorField X) (g : X → ℝ) (x : X) :=
  dir (drift d V W) g x + dir W g x * d.vectorDivergence V x +
    dir V g x * d.vectorDivergence W x

lemma drift_reg (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    Regular (drift d V W) := fun x =>
  (reg_raw d h k x).add_section (reg_raw d k h x)

lemma time₀_reg (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    C∞ (time₀ d V W) := by
  have ht : C∞ (tau d) := fun x => d.intrinsicTrace_smoothAt (d.tensor_smooth.contMDiffAt (x := x))
  have ha : C∞ (algebraic d V W) :=
    (((regular_ricci d h k).neg).add (contMDiff_const.mul
      ((reg_tensor d (raised_regular d h) k).sub (ht.mul (reg_tensor d h k))))).add
        (d.intrinsicEnergyDensity_smooth.mul (pair_reg d h k))
  have hd : C∞ (d.vectorDivergence (drift d V W)) :=
    fun x => d.vectorDivergence_smoothAt (drift_reg d h k x)
  exact hd.add (contMDiff_const.mul ha)

lemma time₁_reg (d : SmoothInitialData X) (h : Regular V) (k : Regular W) (hg : C∞ g) :
    C∞ (time₁ d V W g) := by
  have hv : C∞ (d.vectorDivergence V) := fun x => d.vectorDivergence_smoothAt (h x)
  have hw : C∞ (d.vectorDivergence W) := fun x => d.vectorDivergence_smoothAt (k x)
  exact ((dir_reg (drift_reg d h k) hg).add ((dir_reg k hg).mul hv)).add
    ((dir_reg h hg).mul hw)

omit [T2Space X] in
lemma split_A (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) :
    A d f V W = f • drift d V W + dir W f • V + dir V f • W := by
  have he (U : SpatialVectorField X) : pair d (d.gradient f) U = dir U f :=
    funext fun y => d.gradient_pairing _ _ _
  rw [MetricTest.A,he,he,drift]

lemma time_split (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) (x : X) :
    time d f V W x = confTime d (traceG d f V W) x + f x * time₀ d V W x + time₁ d V W f x +
      (dir V (dir W f) x + dir W (dir V f) x) := by
  have h₁ := (hf x).smul_section (drift_reg d h k x)
  have hw := dir_reg k hf x
  have hv := dir_reg h hf x
  have h₂ := hw.smul_section (h x)
  have h₃ := hv.smul_section (k x)
  rw [time,split_A,d.vectorDivergence_add ((h₁.add_section h₂).mdifferentiableAt (by simp))
      (h₃.mdifferentiableAt (by simp)),
    d.vectorDivergence_add (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
      ((drift_reg d h k x).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul (hw.mdifferentiableAt (by simp)) ((h x).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul (hv.mdifferentiableAt (by simp)) ((k x).mdifferentiableAt (by simp))]
  unfold time₀ time₁ confTime dir
  ring

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
