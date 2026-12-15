import JSPPenrose.AMOuterTransverseChart

/-! The rates of the second fundamental form, its derivative and the Christoffel coefficients. -/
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

open EndJet

def powerOf (p : ℝ) (y : E) := ‖y‖ ^ (-p)

lemma product {p q r : ℝ} (h : p+q = r) :
    (fun z => powerOf p z * powerOf q z) =ᶠ[𝓕] powerOf r := by
  filter_upwards [large] with y hy
  have hp := zero_lt_one.trans_le hy
  rw [powerOf,powerOf,powerOf,← Real.rpow_add hp,← neg_add,h]

lemma weaken {p q : ℝ} (h : p ≤ q) : powerOf q =O[𝓕] powerOf p := by
  apply IsBigO.of_bound'
  filter_upwards [large] with y hy
  simp only [powerOf,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg h)

lemma tensor_rate (hk : TensorDecay 1 (ρ+1) (e.tensorInCoordinates d)) :
    tensorForm C d =O[𝓕] powerOf (ρ+1) ∧ D (tensorForm C d) =O[𝓕] powerOf (ρ+2) := by
  obtain ⟨A,_,r,_,hb⟩ := hk
  have h0 : e.tensorInCoordinates d =O[𝓕] powerOf (ρ+1) := by
    apply IsBigO.of_bound A
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
    rw [powerOf,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using hb 0 (by decide) y hy
  have h1 : D (e.tensorInCoordinates d) =O[𝓕] powerOf (ρ+2) := by
    apply IsBigO.of_bound A
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
    rw [powerOf,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    simpa only [norm_iteratedFDeriv_one,Nat.cast_one,show ρ+1+1 = ρ+2 by ring] using hb 1 (by decide) y hy
  refine ⟨project_big matrixForm h0,?_⟩
  have h := project_big (compL ℝ E CovariantTensor B matrixForm) h1
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [far_target e] with z hz
  exact (matrixForm.hasFDerivAt.comp z
    ((e.tensorInCoordinates_contDiffAt d hz).differentiableAt (by simp)).hasFDerivAt).fderiv.symm

lemma coeff_rate (hd : e.HasRequiredDecay d) (a b : E) :
    coeff C d a b =o[𝓕] low := by
  obtain ⟨hg,hs⟩ := form_regular hd
  apply (raise_big hg _).trans_isLittleO
  apply operator_small
  intro t
  have hu (a b t : E) := apply_small (apply_small (apply_small hs a) b) t
  have hh := (((hu a b t).add (hu b a t)).sub (hu t a b)).const_mul_left (2:ℝ)⁻¹
  apply hh.congr' _ EventuallyEq.rfl
  filter_upwards [far_target e] with z hz
  rw [koszul C d hz,div_eq_inv_mul]

end Transverse

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
