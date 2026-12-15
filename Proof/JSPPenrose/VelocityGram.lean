import JSPPenrose.VelocityCramer

/-! A chart and its metric dual give an invertible Gram system on the whole local window. -/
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

open Matrix

def gram (P : Local.Window o) (d : SmoothInitialData X) (x : X) : Matrix J J ℝ :=
  Matrix.of fun i j => d.metric.inner x (P.field i x) (P.field j x)

def column (P : Local.Window o) (V : SpatialVectorField X) (x : X) (i : J) :=
  δ (P.slot i) x (V x)

omit [T2Space X]

lemma gram_vector (h : P.Flat x) (d : SmoothInitialData X) (V : SpatialVectorField X) :
    gram P d x *ᵥ column P V x =
      fun i => d.metric.inner x (P.field i x) (V x) := by
  funext i
  have he := congrArg (d.metric.inner x (P.field i x)) (h.frame (V x))
  simpa only [gram,of_apply,column,map_sum,map_smul,smul_eq_mul,mul_comm,
    mulVec,dotProduct] using he

lemma biorthogonal (h : P.Flat x) (d : SmoothInitialData X) (i j : J) :
    d.metric.inner x (P.field i x) (P.dual d j x) = if i = j then 1 else 0 := by
  rw [d.metric.symm, Local.Window.dual,d.gradient_pairing,h.coord,h.axis]
  simp [Local.coord,Local.basis, EuclideanSpace.basisFun_apply,eq_comm]

lemma gram_det (h : P.Flat x) (d : SmoothInitialData X) : (gram P d x).det ≠ 0 := by
  let N : Matrix J J ℝ := Matrix.of fun i j => column P (P.dual d j) x i
  have H : gram P d x * N = 1 := by
    ext i j
    change (gram P d x *ᵥ column P (P.dual d j) x) i = _
    rw [gram_vector h,Matrix.one_apply]
    exact biorthogonal h d i j
  intro he
  have hn := congrArg Matrix.det H
  rw [Matrix.det_mul,he,zero_mul,Matrix.det_one] at hn
  exact zero_ne_one hn

lemma admit_column (P : Local.Window o)
    (hg : ∀ i j, Admits o (fun t y => gram P (D t) y i j))
    (hy : ∀ i, Admits o (fun t y => (D t).metric.inner y (P.field i y) (Y t y)))
    (i : J) : Admits o (fun t y => column P (Y t) y i) := by
  apply Admits.solve (L := fun t y => gram P (D t) y)
    (b₁ := fun t y j => (D t).metric.inner y (P.field j y) (Y t y))
    (v := fun t y => column P (Y t) y) hg hy _ i
  filter_upwards [P.near] with y h t
  exact ⟨gram_det h _,gram_vector h _ _⟩

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
