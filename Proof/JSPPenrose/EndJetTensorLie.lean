import JSPPenrose.EndJetChart

/-! Eliminate the connection terms from the Lie derivative of the second fundamental form in end coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

open AsymptoticEnd Matrix
open scoped Matrix.Norms.Elementwise
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}

local notation "B" => Develop.Form SpatialPoint
variable {c : SmoothCoordinateChart X}
open SmoothInitialData


local notation "I₃" => SpatialIndex


local notation "𝑔" => e.metricInCoordinates d
local notation "𝑘" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑈" => pairField e.toSmoothCoordinateChart R

lemma tensor_scalar (hy : y ∈ e.chart.target) (v w u : SpatialPoint) :
    fderiv ℝ (fun z => tensorForm 𝐶 d z v w) y u = fderiv ℝ (tensorForm 𝐶 d) y u v w := by
  have h := (tensor_smooth (d := d) hy).differentiableAt (by simp)
  rw [fderiv_clm_apply (h.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma tensor_deriv (hy : y ∈ e.chart.target) (V : SpatialVectorField X) (v w : SpatialPoint) :
    fderiv ℝ (tensorForm 𝐶 d) y (𝐶.vectorInCoordinates V y) v w =
      mvfderiv (I := 𝓡∂ 3) (fun x => d.secondFundamentalForm x (SmoothFlow.frame 𝐶 v x) (SmoothFlow.frame 𝐶 w x))
        (𝐶.chart.symm y) (V (𝐶.chart.symm y)) := by
  have hp := 𝐶.chart.map_target hy
  have h := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (d.tensor_smooth.contMDiffAt.mdifferentiableAt (by simp))
    ((frame_reg 𝐶 v hp).mdifferentiableAt (by simp))
    ((frame_reg 𝐶 w hp).mdifferentiableAt (by simp))
  have he : (fun z => tensorForm 𝐶 d z v w) =ᶠ[𝓝 y]
      (fun x => d.secondFundamentalForm x (SmoothFlow.frame 𝐶 v x) (SmoothFlow.frame 𝐶 w x)) ∘ 𝐶.chart.symm := by
    filter_upwards [𝐶.chart.open_target.mem_nhds hy] with z hz
    rw [tensor_at,Function.comp_apply,frame_at 𝐶 v hz, frame_at 𝐶 w hz]
  rw [← tensor_scalar hy, he.fderiv_eq,
    𝐶.scalar_derivative_vectorInCoordinates_of_mdifferentiableAt _ V hy h]

def tensorLie (F : E → P) (k : E → B) (z v w : E) :=
  D k z (shift F z) v w + k z (D (shift F) z v) w + k z v (D (shift F) z w)

lemma lie_value (hz : z ∈ e.chart.target) (v w : E) :
    tensorLie 𝑈 (tensorForm 𝐶 d) z v w =
      d.secondFundamentalDerivative (𝐶.chart.symm z) (R.Y (𝐶.chart.symm z))
        (𝐶.inverseDifferential z v) (𝐶.inverseDifferential z w) +
      d.secondFundamentalForm (𝐶.chart.symm z) (d.connection R.Y (𝐶.chart.symm z)
        (𝐶.inverseDifferential z v)) (𝐶.inverseDifferential z w) +
      d.secondFundamentalForm (𝐶.chart.symm z) (𝐶.inverseDifferential z v)
        (d.connection R.Y (𝐶.chart.symm z) (𝐶.inverseDifferential z w)) := by
  have hp := e.chart.map_target hz
  have ht := d.secondFundamentalDerivative_apply (R.Y (𝐶.chart.symm z))
    ((frame_reg 𝐶 v hp).mdifferentiableAt (by simp))
    ((frame_reg 𝐶 w hp).mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at ht
  rw [frame_equation (c := 𝐶) R hz v,frame_equation (c := 𝐶) R hz w,frame_at 𝐶 v hz,frame_at 𝐶 w hz,
    map_sub,sub_apply,map_sub] at ht
  unfold tensorLie
  change D (tensorForm 𝐶 d) z (𝐶.vectorInCoordinates R.Y z) v w +
    tensorForm 𝐶 d z (D (𝐶.vectorInCoordinates R.Y) z v) w +
    tensorForm 𝐶 d z v (D (𝐶.vectorInCoordinates R.Y) z w) = _
  rw [tensor_deriv hz,tensor_at,tensor_at]
  linarith only [ht]

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
