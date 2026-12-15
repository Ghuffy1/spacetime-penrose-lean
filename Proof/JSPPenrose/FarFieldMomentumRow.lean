import JSPPenrose.FarFieldDecay

/-! The exact affine momentum increment on each coordinate vector, uniformly in the parameter. -/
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


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {f g : X → ℝ}
open AsymptoticEnd SmoothInitialData
local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

variable {Z : Dyads X} (h : Dyads.Matches e d Z p)
local notation "𝑫" => Z.family d

lemma divergence_step {M Q R U : TensorField} (he : U =ᶠ[𝓝 z] Q + s • R)
    (hq : DifferentiableAt ℝ Q z) (hr : DifferentiableAt ℝ R z) (i : I₃) :
    tensorDivergence M U z i = tensorDivergence M Q z i + s * tensorDivergence M R z i := by
  have hd (a b : I₃) :
      partialDerivative a (fun y => U y b i) z =
        partialDerivative a (fun y => Q y b i) z + s * partialDerivative a (fun y => R y b i) z := by
    have he' : (fun y => U y b i) =ᶠ[𝓝 z]
        (tensorEntryMap b i ∘ Q) + s • (tensorEntryMap b i ∘ R) := by
      filter_upwards [he] with x hx
      rw [hx]
      rfl
    have h₁ := (tensorEntryMap b i).differentiableAt.comp z hq
    have h₂ := (tensorEntryMap b i).differentiableAt.comp z hr
    rw [partialDerivative,he'.fderiv_eq,fderiv_add h₁ (h₂.const_smul s),
      fderiv_const_smul h₂,add_apply,smul_apply]
    rfl
  rw [tensorDivergence,tensorDivergence,tensorDivergence,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [hd,he.self_of_nhds,Pi.add_apply,Pi.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,mul_left_comm _ s,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

lemma germ {f : E → Prop} (h : ∀ᶠ z in 𝓕, f z) :
    ∀ᶠ z in 𝓕, ∀ᶠ y in 𝓝 z, f y := by
  obtain ⟨K,hK,hc⟩ := mem_cocompact.mp h
  filter_upwards [hK.compl_mem_cocompact] with z hz
  exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hz) hc

include h in
lemma momentum_row :
    ∀ᶠ z in 𝓕, ∀ (s : ℝ) (i : I₃),
    (𝑫 s).momentumCovector (e.chart.symm z) (e.coordinateVector i (e.chart.symm z)) =
      d.momentumCovector (e.chart.symm z) (e.coordinateVector i (e.chart.symm z)) +
        s * tensorDivergence 𝒈 (polar p) z i := by
  filter_upwards [germ (momentum_uniform h),far_target e] with z hz ht s i
  rw [(𝑫 s).momentum_eq_traceReversed_divergence,d.momentum_eq_traceReversed_divergence,
    e.intrinsicDivergence_eq_coordinates _ _ ht,e.intrinsicDivergence_eq_coordinates _ _ ht]
  exact divergence_step (M:=𝒈) (s:=s) (U:=e.tensorInCoordinates (𝑫 s).traceReversedData)
    (hz.mono fun _ h₁ => h₁ s)
    ((e.tensorInCoordinates_contDiffAt d.traceReversedData ht).differentiableAt (by simp))
      ((polar_reg p).differentiable (by simp) z) i

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
