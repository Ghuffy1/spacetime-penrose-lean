import JSPPenrose.PolynomialJet
import JSPPenrose.LocalBoundaryIdentity

/-! Compact interior tensor tests preserve both boundary expansions for the entire family. -/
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

open RestCorrection AsymptoticEnd
variable {s : ℝ} (h : Fields d A L) {R₁ : Set X}

lemma fixed_metric (s : ℝ) (hv : A x = 0) : (data h s).metric.inner x = d.metric.inner x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change metric d A s x v w = _
  simp [metric_value h.metric_symm,hv]

lemma fixed_tensor (s : ℝ) (hl : L x = 0) :
    (data h s).secondFundamentalForm x = K x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have he : 𝑡 x = 0 := by
    rw [Dust.trace,hl,tr]
    exact map_zero _
  change tensor d L s x v w = _
  simp [tensor_value,hl,he]

lemma same (s : ℝ) (ha : ∀ᶠ y in 𝓝 x, A y = 0 ∧ L y = 0) : SameNear (data h s) d x :=
  ⟨ha.mono fun _ hy => fixed_metric h s hy.1,ha.mono fun _ hy => fixed_tensor h s hy.2⟩

lemma fields (k : Dust.CompactTest d A L T) : Fields d A L :=
  ⟨k.metric,k.symm,k.curvature,k.dual⟩

variable (k : Dust.CompactTest d A L T)

lemma near_seam (s : ℝ) (p : BoundaryPoint X) : SameNear (data (fields k) s) d p.val := by
  obtain ⟨R,hR,hi,h0⟩ := k.support
  have hn : p.val ∉ R := fun hR' =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hi hR') p.property
  apply same
  filter_upwards [hR.isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact ⟨(h0 y hy).1,(h0 y hy).2.1⟩

lemma boundary (s : ℝ) (p : BoundaryPoint X) (r : HorizonSign) :
    (data (fields k) s).boundaryUnitNormal.nullExpansion r p =
      d.boundaryUnitNormal.nullExpansion r p :=
  (near_seam k s p).expansion r

end Polynomial

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
