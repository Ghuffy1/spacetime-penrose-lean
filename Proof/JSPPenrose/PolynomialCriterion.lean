import JSPPenrose.PolynomialBilinear

/-! A smoothness and boundedness criterion for bilinear forms tested against global sections. -/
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

namespace Polynomial

omit [Fintype ι] [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma smooth_sum {s : Finset ι} {k : ι → X → ℝ} (h : ∀ i ∈ s, SD (k i) x) :
    SD (fun y => ∑ i ∈ s, k i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contMDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma smooth_of_global {q : Bilinear X}
    (h : ∀ V W : SpatialVectorField X, Regular V → Regular W →
      C∞ (fun y => q y (V y) (W y))) : Smooth q := by
  intro x
  apply smooth_form_at
  intro U V hu hv
  obtain ⟨P⟩ := Local.window x
  have h1 (i) : SD (along U (P.slot i)) x :=
    (P.slot_reg i x).mvfderiv hu (by simp)
  have h2 (j) : SD (along V (P.slot j)) x :=
    (P.slot_reg j x).mvfderiv hv (by simp)
  have hs : SD (fun y => ∑ i, ∑ j, along U (P.slot i) y *
      (along V (P.slot j) y * q y (P.field i y) (P.field j y))) x := by
    apply smooth_sum
    intro i _
    apply smooth_sum
    intro j _
    exact (h1 i).mul ((h2 j).mul (h _ _ (P.field_reg i) (P.field_reg j) x))
  apply hs.congr_of_eventuallyEq
  filter_upwards [P.near] with y hy
  have hk (i : J) : ∑ j, along V (P.slot j) y * q y (P.field i y) (P.field j y) =
      q y (P.field i y) (V y) := fixed_lift P hy V (q y (P.field i y))
  simp_rw [← Finset.mul_sum,hk]
  exact (fixed_lift P hy U ((q y).flip (V y))).symm

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma bounded (q : Bilinear X) (x : X)
    (h : ∀ v, v ≠ 0 → 0 < q x v v) :
    Bornology.IsVonNBounded ℝ {v : SpatialTangent x | q x v v < 1} :=
  CoordinateInitialData.positiveForm_isVonNBounded (E:=SpatialPoint) (q x) h

end Polynomial

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
