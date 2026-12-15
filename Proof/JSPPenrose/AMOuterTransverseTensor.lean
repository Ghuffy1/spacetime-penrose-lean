import JSPPenrose.AMOuterTransverseChart

/-! The covariant derivative of the physical second fundamental form in a smooth chart. -/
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
open EndJet

def covariant (a b t y : E) :=
  d.secondFundamentalDerivative (c.chart.symm y) (c.inverseDifferential y a)
    (c.inverseDifferential y b) (c.inverseDifferential y t)

lemma tensor_deriv (hy : y ∈ c.chart.target) (a b t : E) :
    D (tensorForm c d) y a b t =
      covariant c d a b t y +
      tensorForm c d y (coeff c d a b y) t + tensorForm c d y b (coeff c d a t y) := by
  have hp := c.chart.map_target hy
  have hb := (frame_reg c b hp).mdifferentiableAt (by simp)
  have ht := (frame_reg c t hp).mdifferentiableAt (by simp)
  have hs := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (d.tensor_smooth.contMDiffAt.mdifferentiableAt (by simp)) hb ht
  have he : (fun z => tensorForm c d z b t) =ᶠ[𝓝 y]
      (fun x => d.secondFundamentalForm x (SmoothFlow.frame c b x) (SmoothFlow.frame c t x)) ∘
        c.chart.symm := by
    filter_upwards [c.chart.open_target.mem_nhds hy] with z hz
    rw [tensor_at,Function.comp_apply,frame_at c b hz,frame_at c t hz]
  have hg := d.secondFundamentalDerivative_apply (c.inverseDifferential y a) hb ht
  unfold tensorDerivativeOnFields at hg
  rw [frame_at c b hy,frame_at c t hy] at hg
  have hh := congrArg (fun m : E →L[ℝ] ℝ => m a) he.fderiv_eq
  have hf : DifferentiableAt ℝ (tensorForm c d) y :=
    matrixForm.differentiableAt.comp y ((c.tensorInCoordinates_contDiffAt d hy).differentiableAt (by simp))
  rw [fderiv_clm_apply (hf.clm_apply (differentiableAt_const b)) (differentiableAt_const t),
    fderiv_clm_apply hf (differentiableAt_const b)] at hh
  simp [partial_scalar c hy hs] at hh
  rw [covariant,tensor_at,tensor_at,coeff_at c d hy,coeff_at c d hy]
  linarith only [hg,hh]

def codazzi (a b t y : E) := covariant c d a b t y - covariant c d b a t y
def curl (a b t y : E) := D (tensorForm c d) y a b t - D (tensorForm c d) y b a t
def error (a b t y : E) :=
  tensorForm c d y b (coeff c d a t y) - tensorForm c d y a (coeff c d b t y)

lemma curl_eq (hy : y ∈ c.chart.target) (a b t : E) :
    curl c d a b t y = codazzi c d a b t y + error c d a b t y := by
  rw [curl,tensor_deriv c d hy,tensor_deriv c d hy,coeff_symm c d hy b a,codazzi,error]
  ring

end Transverse

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
