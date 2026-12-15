import JSPPenrose.VariationCurvature
import JSPPenrose.AmbientVectorGreenAlgebra

/-! Locality of divergence and the bilinear scalar Green current for the metric tests. -/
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

open ContinuousLinearMap
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 105000

namespace MetricTest
variable {U Z : SpatialVectorField X}

omit [T2Space X] in
lemma div_local_zero (d : SmoothInitialData X) (hv : Regular V)
    (hz : ∀ᶠ y in 𝓝 x, V y = 0) : d.vectorDivergence V x = 0 := by
  have hs : C∞ (fun _ : X => (0:ℝ)) := contMDiff_const
  let Z : SpatialVectorField X := (fun _ : X => (0:ℝ)) • V
  have he : V =ᶠ[𝓝 x] Z := by
    filter_upwards [hz] with y hy
    change V y = (0:ℝ) • V y
    rw [zero_smul,hy]
  have hd := (hv x).mdifferentiableAt (by simp)
  have hk := ((hs x).smul_section (hv x)).mdifferentiableAt (by simp)
  have ht : d.vectorDivergence V x = d.vectorDivergence Z x :=
    congrArg (fun L : SpatialTangent x →L[ℝ] SpatialTangent x =>
      LinearMap.trace ℝ (SpatialTangent x) L.toLinearMap)
      (d.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hk (by simp) he)
  rw [ht,show Z = (fun _ : X => (0:ℝ)) • V from rfl,
    d.vectorDivergence_smul ((hs x).mdifferentiableAt (by simp)) hd]
  simp only [mvfderiv_const,zero_mul,zero_apply,add_zero]

def scalarCurrent (d : SmoothInitialData X) (f g : X → ℝ) : SpatialVectorField X :=
  g • d.gradient f - f • d.gradient g

omit [T2Space X] in
lemma regular_scalar (d : SmoothInitialData X) (hf : C∞ f) (hg : C∞ g) :
    Regular (scalarCurrent d f g) :=
  fun x => ((hg x).smul_section (d.gradient_smooth (hf x))).sub_section
    ((hf x).smul_section (d.gradient_smooth (hg x)))

lemma scalar_div (d : SmoothInitialData X) (hf : C∞ f) (hg : C∞ g) (x : X) :
    d.vectorDivergence (scalarCurrent d f g) x =
      g x * d.laplacian f x - f x * d.laplacian g x := by
  have ha := d.gradient_smooth (hf x)
  have hb := d.gradient_smooth (hg x)
  rw [scalarCurrent,d.vectorDivergence_sub (((hg x).smul_section ha).mdifferentiableAt (by simp))
      (((hf x).smul_section hb).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((hg x).mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)),
    d.vectorDivergence_gradient,d.vectorDivergence_gradient,
    ← d.gradient_pairing g,← d.gradient_pairing f,d.metric.symm x (d.gradient f x)]
  ring

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
