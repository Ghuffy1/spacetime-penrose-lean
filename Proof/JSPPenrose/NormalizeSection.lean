import JSPPenrose.NormalizeFrame
import JSPPenrose.FiniteBilinearSmoothness
import JSPPenrose.MomentumTraceReversal

/-! Smoothness of covariant bilinear forms tested on local vector fields. -/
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
omit [T2Space X] in
theorem section_of_tests
    {form : (point : X) → SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ}
    {point : X}
    (heval : ∀ first second : (other : X) → SpatialTangent other,
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun other => TotalSpace.mk' (SpatialPoint) other (first other)) point →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun other => TotalSpace.mk' (SpatialPoint) other (second other)) point →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun other => form other (first other) (second other)) point) :
    ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, (SpatialPoint) →L[ℝ] (SpatialPoint) →L[ℝ] ℝ)) ∞
      (fun other => TotalSpace.mk' ((SpatialPoint) →L[ℝ] (SpatialPoint) →L[ℝ] ℝ)
        other (form other)) point := by
  let trivialization := trivializationAt (SpatialPoint) (SpatialTangent : X → Type _) point
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_bilinear_of_evaluations
  intro first second
  let firstField : (other : X) → SpatialTangent other := fun other => trivialization.symmL ℝ other first
  let secondField : (other : X) → SpatialTangent other := fun other => trivialization.symmL ℝ other second
  have hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' (SpatialPoint) other (firstField other)) point := by
    apply (trivialization.contMDiffAt_section_iff (s := firstField) hpoint).mpr
    apply (contMDiffAt_const : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
      (fun _ : X => first) point).congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    simp only [firstField, trivialization.symmL_apply hother,
      trivialization.apply_mk_symm hother]
  have hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' (SpatialPoint) other (secondField other)) point := by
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
      ContinuousLinearMap.inCoordinates (SpatialPoint) (SpatialTangent : X → Type _)
        ((SpatialPoint) →L[ℝ] ℝ) (fun x => SpatialTangent x →L[ℝ] ℝ)
        point other point other (form other) first second = _)

def SmoothForm (K : IntrinsicTensorField X) : Prop :=
  ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (K x))

namespace Dyads
variable (A : Dyads X)

def stressForm (d : SmoothInitialData X) : IntrinsicTensorField X :=
  fun x => ∑ i, ((d.metric.inner x (A.left i x)).smulRight (d.metric.inner x (A.right i x)) +
    (d.metric.inner x (A.right i x)).smulRight (d.metric.inner x (A.left i x)))

omit [T2Space X] in
lemma stressForm_value (d : SmoothInitialData X) (x : X) (v w : SpatialTangent x) :
    A.stressForm d x v w = A.formAt d x v w := by
  simp only [stressForm,formAt,sum_apply,add_apply,smulRight_apply,smul_apply,smul_eq_mul]

omit [T2Space X] in
lemma stressForm_symmetric (d : SmoothInitialData X) (x : X) (v w : SpatialTangent x) :
    A.stressForm d x v w = A.stressForm d x w v := by
  rw [stressForm_value,stressForm_value,formAt,formAt]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [T2Space X] in
lemma stressForm_regular (d : SmoothInitialData X) : SmoothForm (A.stressForm d) := by
  intro x
  apply section_of_tests
  intro v w hv hw
  simp only [stressForm_value,formAt]
  apply ContMDiffAt.sum
  intro i _
  have hl := A.smooth₁ i x
  have hr := A.smooth₂ i x
  have hm := d.metric.contMDiff.contMDiffAt (x := x)
  exact ((tensorEvaluation_smoothAt hm hl hv).mul (tensorEvaluation_smoothAt hm hr hw)).add
    ((tensorEvaluation_smoothAt hm hr hv).mul (tensorEvaluation_smoothAt hm hl hw))

end Dyads
end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
