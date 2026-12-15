import JSPPenrose.AMOuterNullChart

/-! Christoffel coefficients and the coordinate Koszul formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Transverse

open scoped Develop.Instances RealInnerProductSpace Matrix.Norms.Elementwise
open Develop Asymptotics
local notation "𝓕" => cocompact SpatialPoint
local notation "B" => Develop.Form SpatialPoint
local notation "D" => fderiv ℝ
local notation "C" => e.toSmoothCoordinateChart
variable {ρ : ℝ} {w a b t : E}

variable (c : SmoothCoordinateChart X) (d : SmoothInitialData X)

def coeff (a b : E) :=
  c.vectorInCoordinates (fun x => d.connection (SmoothFlow.frame c b) x (SmoothFlow.frame c a x))

lemma coeff_at (hy : y ∈ c.chart.target) (a b : E) :
    c.inverseDifferential y (coeff c d a b y) =
      d.connection (SmoothFlow.frame c b) (c.chart.symm y) (c.inverseDifferential y a) := by
  rw [coeff,c.inverseDifferential_vectorInCoordinates _ hy,frame_at c a hy]

lemma coeff_symm (hy : y ∈ c.chart.target) (a b : E) : coeff c d a b y = coeff c d b a y := by
  apply c.inverseDifferential_injective hy
  rw [coeff_at c d hy,coeff_at c d hy,frame_symm c d hy b a]

lemma frame_metric (hy : y ∈ c.chart.target) (a b t : E) :
    D (form c d) y a b t =
      form c d y (coeff c d a b y) t + form c d y (coeff c d a t y) b := by
  have hp := c.chart.map_target hy
  have ht := d.connection_metricDerivative_zero (SmoothFlow.frame c a (c.chart.symm y))
    ((frame_reg c b hp).mdifferentiableAt (by simp))
    ((frame_reg c t hp).mdifferentiableAt (by simp))
  have ha : c.vectorInCoordinates (SmoothFlow.frame c a) y = a :=
    c.inverseDifferential_injective hy
      ((c.inverseDifferential_vectorInCoordinates _ hy).trans (frame_at c a hy))
  have he := form_deriv c d hy (SmoothFlow.frame c a) b t
  rw [ha,frame_at c a hy] at he
  rw [he,form_at,form_at,coeff_at c d hy,coeff_at c d hy]
  unfold tensorDerivativeOnFields at ht
  rw [frame_at c a hy,frame_at c b hy,frame_at c t hy,
    d.metric.symm _ (c.inverseDifferential y b)] at ht
  linarith only [ht]

lemma koszul (hy : y ∈ c.chart.target) (a b t : E) :
    form c d y (coeff c d a b y) t =
      (D (form c d) y a b t + D (form c d) y b a t - D (form c d) y t a b) / 2 := by
  rw [frame_metric c d hy,frame_metric c d hy,frame_metric c d hy,coeff_symm c d hy b a,
    coeff_symm c d hy t a,coeff_symm c d hy t b]
  ring

end Transverse

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
