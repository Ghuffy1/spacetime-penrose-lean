import JSPPenrose.VelocityEnergy
import JSPPenrose.FiniteBilinearSmoothness
import JSPPenrose.CoordinateInitialData

/-! Smoothness of a covariant tensor from evaluation in bundle coordinates. -/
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
abbrev Bilinear (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] :=
  ∀ y : X, SpatialTangent y →L[ℝ] SpatialTangent y →L[ℝ] ℝ

def Smooth (q : Bilinear X) :=
  ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
    (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) y (q y))
omit [T2Space X] in
lemma smooth_form_at
    {form : (point : X) → SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ}
    {point : X}
    (heval : ∀ first second : (other : X) → SpatialTangent other,
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun other => TotalSpace.mk' SpatialPoint other (first other)) point →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun other => TotalSpace.mk' SpatialPoint other (second other)) point →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun other => form other (first other) (second other)) point) :
    ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        other (form other)) point := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : X → Type _) point
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_bilinear_of_evaluations
  intro first second
  let firstField : (other : X) → SpatialTangent other := fun other => trivialization.symmL ℝ other first
  let secondField : (other : X) → SpatialTangent other := fun other => trivialization.symmL ℝ other second
  have hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (firstField other)) point := by
    apply (trivialization.contMDiffAt_section_iff (s := firstField) hpoint).mpr
    apply (contMDiffAt_const : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
      (fun _ : X => first) point).congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    simp only [firstField, trivialization.symmL_apply hother,
      trivialization.apply_mk_symm hother]
  have hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (secondField other)) point := by
    apply (trivialization.contMDiffAt_section_iff (s := secondField) hpoint).mpr
    apply (contMDiffAt_const : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
      (fun _ : X => second) point).congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    simp only [secondField, trivialization.symmL_apply hother,
      trivialization.apply_mk_symm hother]
  apply (heval firstField secondField hfirst hsecond).congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
  simpa +instances only [firstField, secondField, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
    trivialization.symmL_apply hother] using!
    (inCoordinates_apply_eq₂ hother hother (by simp) :
      ContinuousLinearMap.inCoordinates SpatialPoint (SpatialTangent : X → Type _)
        (SpatialPoint →L[ℝ] ℝ) (fun x => SpatialTangent x →L[ℝ] ℝ)
        point other point other (form other) first second = _)



end Polynomial

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
