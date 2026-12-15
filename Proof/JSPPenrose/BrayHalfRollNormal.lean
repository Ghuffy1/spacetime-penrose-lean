import JSPPenrose.AMOuterFoldChart
import JSPPenrose.FullMetricPrincipalPart
import JSPPenrose.TraceIntrinsicExpansion

/-! Coordinate form of the mean curvature on orthogonal time levels. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

open FixedProfileJet.ExhaustionData AMOuter AMOuter.FoldBox CollarCoordinates
open scoped Matrix.Norms.Elementwise
variable {G A : TensorField} {x y : SpatialPoint} {φ : ℝ → ℝ} {i j k : SpatialIndex}
local notation "e₀" => spatialDirection 0

open FixedProfileJet.Exterior Matrix

def time (x : SpatialPoint) : ℝ := x 0
def axis : CartesianPoint := Pi.single (0 : SpatialIndex) (1:ℝ)

theorem time_partial (x : SpatialPoint) (i : SpatialIndex) :
    partialDerivative i time x = axis i := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) (0 : SpatialIndex)) x (spatialDirection i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis,spatialDirection,PiLp.single_apply,Pi.single_apply,eq_comm]

theorem time_grad (x : SpatialPoint) : grad time x = axis :=
  funext (time_partial x)

theorem time_hessian (G : TensorField) (x : SpatialPoint) (i j : SpatialIndex) :
    coordinateHessian G time x i j = -coordinateChristoffel G x 0 i j := by
  have hd : partialDerivative j time = fun _ => axis j := funext fun y => time_partial y j
  rw [coordinateHessian,hd]
  simp_rw [time_partial]
  simp [partialDerivative,axis,Pi.single_apply]

theorem axis_mul (g : CovariantTensor) (i : SpatialIndex) : (g *ᵥ axis) i = g i 0 := by
  simp [axis,mulVec,dotProduct,Pi.single_apply]

theorem axis_square (g : CovariantTensor) : covSquare g axis = g 0 0 := by
  simp [covSquare,dotProduct,axis_mul,show ∀ i, axis i = if i = 0 then 1 else 0 by
    intro i; simp [axis,Pi.single_apply]]

theorem axis_tangent (g : CovariantTensor) (i j : SpatialIndex) :
    tangentMatrix g axis 0 i j = g i j - (g 0 0)⁻¹ * (g i 0 * g j 0) := by
  simp only [tangentMatrix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,axis_square,
    add_zero,vecMulVec_apply,axis_mul]

theorem inv_mixed {g : CovariantTensor} (hg : g.PosDef) (h : ∀ i, i ≠ 0 → g 0 i = 0)
    (hj : j ≠ 0) : g⁻¹ 0 j = 0 := by
  have hd : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have he := congrArg (fun A : CovariantTensor => A 0 j) (Matrix.mul_nonsing_inv g hd)
  change (g * g⁻¹) 0 j = (1:CovariantTensor) 0 j at he
  rw [Matrix.mul_apply,Finset.sum_eq_single (0 : SpatialIndex),Matrix.one_apply,
    ite_eq_right (Ne.symm hj)] at he
  · exact (mul_eq_zero.mp he).resolve_left (show 0 < g 0 0 from hg.diag_pos).ne'
  · intro i _ hi
    rw [h i hi,zero_mul]
  simp

theorem time_hessian_leaf (hG : (G x).PosDef) (hs : ∀ᶠ y in 𝓝 x, (G y).IsSymm)
    (h : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ 0 → G y 0 i = 0) (hi : i ≠ 0) (hj : j ≠ 0) :
    coordinateHessian G time x i j =
      (G x)⁻¹ 0 0 * tensorPartialDerivative 0 G x i j / 2 := by
  have ha : (fun y => G y 0 j) =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ hy => hy _ hj
  have hb : (fun y => G y i 0) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h,hs] with y hy hsym
    exact (hsym.apply 0 i).trans (hy _ hi)
  rw [time_hessian,coordinateChristoffel,Finset.sum_eq_single (0 : SpatialIndex)]
  · rw [partialDerivative_congr ha,partialDerivative_congr hb]
    simp [partialDerivative,tensorPartialDerivative]
    ring
  · intro l _ hl
    rw [inv_mixed hG h.self_of_nhds hl,zero_mul]
  simp
end JSPPenrose.BrayHalf.Rounding
