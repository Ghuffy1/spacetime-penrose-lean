import JSPPenrose.NormalizeCut
import JSPPenrose.NormalizeIntegral
import JSPPenrose.NormalizeADM

/-! The conformal test current and its exact divergence under the lapse equation. -/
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

open FiberBundle Module
def conformal (R : Potentials d) (f : X → ℝ) : SpatialVectorField X :=
  f • electric R - R.u • d.gradient f

def conformalPair (R : Potentials d) (f : X → ℝ) (x : X) :=
  -(R.u x * d.laplacian f x) + d.secondFundamentalForm x (R.Y x) (d.gradient f x)

omit [T2Space X] in
lemma conformal_regular (R : Potentials d) (hf : C∞ f) : Regular (conformal R f) :=
  fun x => ((hf x).smul_section (electric_reg R x)).sub_section
    ((R.lapse x).smul_section (d.gradient_smooth (hf x)))

omit [T2Space X] in
lemma div_conformal (H : Equations R) (hf : C∞ f) :
    d.vectorDivergence (conformal R f) = conformalPair R f := by
  funext x
  have he := electric_reg R x
  have hg := d.gradient_smooth (hf x)
  have hh : d.vectorDivergence (d.gradient f) x = d.laplacian f x := by
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    let a := stdOrthonormalBasis ℝ (SpatialTangent x)
    rw [divergence_sum d x a,d.laplacian_eq_sum _ x a]
    rfl
  rw [conformal,d.vectorDivergence_sub (((hf x).smul_section he).mdifferentiableAt (by simp))
    (((R.lapse x).smul_section hg).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((R.lapse x).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    H.balance,hh,← d.gradient_pairing f,d.metric.symm x (d.gradient f x),electric_pair,
    Potentials.force,conformalPair]
  ring

omit [T2Space X] in
lemma Scalar.gradient_zero (h : Scalar e f a) (d : SmoothInitialData X)
    (hx : x₀ ∈ (𝓡∂ 3).boundary X) : d.gradient f x₀ = 0 := by
  have hh : ∀ v, d.metric.inner x₀ (d.gradient f x₀) v = 0 := by
    intro v
    rw [d.gradient_pairing,mvfderiv_eq_of_eventuallyEq (h.near x₀ hx),mvfderiv_const,zero_apply]
  by_contra hn
  exact (d.metric.pos x₀ _ hn).ne' (hh _)

omit [T2Space X] in
lemma conformal_zero (h : Scalar e f a) (R : Potentials d) (x : X)
    (hx : x ∈ (𝓡∂ 3).boundary X) : conformal R f x = 0 := by
  change f x • electric R x - R.u x • d.gradient f x = 0
  rw [(h.near x hx).self_of_nhds,h.gradient_zero d hx,zero_smul,smul_zero,sub_zero]

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
