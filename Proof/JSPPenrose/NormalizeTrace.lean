import JSPPenrose.NormalizeSection

/-! The inverse trace reversal gives a smooth family of physical extrinsic curvatures. -/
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

open FiberBundle Module
namespace Dyads
variable (A : Dyads X)

def changeForm (d : SmoothInitialData X) : IntrinsicTensorField X :=
  fun x => A.stressForm d x - (d.intrinsicTrace (A.stressForm d) x / 2) • d.metric.inner x

omit [T2Space X] in
lemma change_regular (d : SmoothInitialData X) : SmoothForm (A.changeForm d) := by
  have hs := A.stressForm_regular d
  have ht : C∞ (d.intrinsicTrace (A.stressForm d)) := fun x => d.intrinsicTrace_smoothAt (hs x)
  unfold SmoothForm at hs
  have hu : C∞ (fun x => d.intrinsicTrace (A.stressForm d) x / 2) :=
    ht.div_const _
  exact hs.sub_section (hu.smul_section d.metric.contMDiff)

def family (d : SmoothInitialData X) (s : ℝ) : SmoothInitialData X where
  metric := d.metric
  secondFundamentalForm x := d.secondFundamentalForm x + s • A.changeForm d x
  tensor_symmetric x v w := by
    simp only [changeForm,add_apply,sub_apply,smul_apply,smul_eq_mul]
    rw [d.tensor_symmetric x v w,A.stressForm_symmetric d x v w,d.metric.symm x v w]
  tensor_smooth := by
    have hc : C∞ (fun _ : X => s) := contMDiff_const
    have hu := A.change_regular d
    unfold SmoothForm at hu
    exact d.tensor_smooth.add_section (hc.smul_section hu)
  compact_boundary := d.compact_boundary

omit [T2Space X] in
lemma trace_change (d : SmoothInitialData X) (x : X) :
    d.intrinsicTrace (A.changeForm d) x = -(d.intrinsicTrace (A.stressForm d) x / 2) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let a := stdOrthonormalBasis ℝ (SpatialTangent x)
  have hdim : finrank ℝ (SpatialTangent x) = 3 := by
    change finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hg (i) : d.metric.inner x (a i) (a i) = 1 := by
    change inner ℝ (a i) (a i) = 1
    rw [real_inner_self_eq_norm_sq,a.orthonormal.1 i,one_pow]
  rw [d.intrinsicTrace_eq_sum _ x a]
  simp only [changeForm,sub_apply,smul_apply,smul_eq_mul,hg,mul_one,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← d.intrinsicTrace_eq_sum (A.stressForm d) x a,hdim]
  norm_num
  ring

omit [T2Space X] in
lemma trace_family (d : SmoothInitialData X) (s : ℝ) (x : X) :
    (A.family d s).intrinsicTrace (A.family d s).secondFundamentalForm x =
      d.intrinsicTrace d.secondFundamentalForm x - s * (d.intrinsicTrace (A.stressForm d) x / 2) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let a := stdOrthonormalBasis ℝ (SpatialTangent x)
  change d.intrinsicTrace (fun y => d.secondFundamentalForm y + s • A.changeForm d y) x = _
  rw [d.intrinsicTrace_eq_sum _ x a]
  simp only [add_apply,smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    ← d.intrinsicTrace_eq_sum d.secondFundamentalForm x a,
    ← d.intrinsicTrace_eq_sum (A.changeForm d) x a,A.trace_change,mul_neg,sub_eq_add_neg]

end Dyads
end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
