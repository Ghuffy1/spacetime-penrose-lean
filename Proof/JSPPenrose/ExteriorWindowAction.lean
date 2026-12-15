import JSPPenrose.ExteriorWindowGradient
import JSPPenrose.ExteriorPowers
import JSPPenrose.ExteriorCurrent

/-! Exact integration by parts against the square of the two-radius cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory DeGiorgi

def squareTest (η : SpatialPoint → ℝ) (x : SpatialPoint) := η x * η x

def cross (η : SpatialPoint → ℝ) (V : SpatialPoint → CartesianPoint) (x : SpatialPoint) :=
  ∑ i, partialDerivative i (squareTest η) x * V x i

def action (η : SpatialPoint → ℝ) (V : SpatialPoint → CartesianPoint) (x : SpatialPoint) :=
  cross η V x + squareTest η x * spatialDivergence V x

variable {η : SpatialPoint → ℝ} {V : SpatialPoint → CartesianPoint} {x : SpatialPoint}

theorem action_integral (hs : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hv : ∀ y ∈ tsupport η, ContDiffAt ℝ 1 V y) :
    Integrable (action η V) ∧ (∫ y, action η V y) = 0 := by
  have h : ContDiff ℝ 1 (squareTest η) := hs.mul hs
  have h₀ : HasCompactSupport (squareTest η) := hc.mul_right
  have sub : tsupport (squareTest η) ⊆ tsupport η := by
    apply closure_mono
    intro y hy
    exact fun h' => hy (by simp [squareTest,h'])
  have hy : ∀ y ∈ tsupport (squareTest η), ContDiffAt ℝ 1 V y :=
    fun y h' => hv y (sub h')
  exact ⟨integrable_spatial_integrationByParts_of_support h hy h₀,
    integral_spatial_integrationByParts_of_support h hy h₀⟩

theorem cross_bound (h : DifferentiableAt ℝ η x) (V : SpatialPoint → CartesianPoint) :
    |cross η V x| ≤ 6 * |η x| * ‖fderiv ℝ η x‖ * ‖V x‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound (i : SpatialIndex) : |partialDerivative i (squareTest η) x * V x i| ≤
      2 * |η x| * ‖fderiv ℝ η x‖ * ‖V x‖ := by
    have h1 : |partialD i η x| ≤ ‖fderiv ℝ η x‖ :=
      (norm_le_pi_norm (grad η x) i).trans (grad_norm η x)
    have eq : partialDerivative i (squareTest η) x = 2 * η x * partialD i η x := by
      change partialD i (fun y => η y * η y) x = _
      rw [grad_mul h h]
      ring
    rw [eq,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_le_pi_norm (V x) i)
      (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)).trans_eq ?_
  simp [SpatialIndex]
  ring

theorem action_zero (hx : x ∉ tsupport η) (V : SpatialPoint → CartesianPoint) :
    action η V x = 0 := by
  have h : x ∉ tsupport (squareTest η) := by
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [squareTest,hy]
  simp [action,cross,partialDerivative,fderiv_of_notMem_tsupport ℝ h,
    image_eq_zero_of_notMem_tsupport h]

end JSPPenrose.FixedProfileJet.Exterior
