import JSPPenrose.BrayHalfRollChain

/-! Retiming changes the regular second jet by a single normal acceleration. -/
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

theorem partial_smul (hφ : DifferentiableAt ℝ φ (x 0)) (hG : DifferentiableAt ℝ G x)
    (i : SpatialIndex) :
    tensorPartialDerivative i (fun y => φ (y 0) • G y) x =
      φ (x 0) • tensorPartialDerivative i G x +
        (deriv φ (x 0) * (spatialDirection i) 0) • G x := by
  ext j k
  exact gaussian_partialDerivative_mul hφ
    ((tensorEntryMap j k).differentiableAt.comp x hG) i

def first (G : TensorField) (d : ℝ) (x : SpatialPoint) (i : SpatialIndex) :=
  scale d i • tensorPartialDerivative i G x

def second (G : TensorField) (d : ℝ) (x : SpatialPoint) (i j : SpatialIndex) :=
  scale d j • scale d i • tensorPartialDerivative i (tensorPartialDerivative j G) x

theorem chain_second (h : ContDiff ℝ ∞ φ) (hG : ContDiffAt ℝ ∞ G (retime φ x))
    (i j : SpatialIndex) :
    tensorPartialDerivative i (tensorPartialDerivative j (G ∘ retime φ)) x =
      second G (deriv φ (x 0)) (retime φ x) i j +
        normalSecondJet (tensorPartialDerivative 0 G (retime φ x))
          (deriv (deriv φ) (x 0)) i j := by
  let w := fun t => scale (deriv φ t) j
  let F := tensorPartialDerivative j G
  have hw : HasDerivAt w (deriv (deriv φ) (x 0) * (spatialDirection j) 0) (x 0) := by
    by_cases hj : j = 0
    · subst j
      simpa only [w,scale,ite_true,spatialDirection,PiLp.single_eq_same,mul_one] using
        (((contDiff_infty_iff_deriv.mp h).2.differentiable (by simp)) (x 0)).hasDerivAt
    have hz : (spatialDirection j) 0 = 0 := by
      simp [spatialDirection,Ne.symm hj]
    simp only [w,scale,ite_eq_right hj,hz,mul_zero]
    exact hasDerivAt_const _ _
  have hd := (partial_smooth hG j).differentiableAt (by simp)
  have he : tensorPartialDerivative j (G ∘ retime φ) =ᶠ[𝓝 x]
      fun y => w (y 0) • (F ∘ retime φ) y := by
    have hn := (show ContDiffAt ℝ 1 G (retime φ x) from hG.of_le (by simp)).eventually (by simp)
    filter_upwards [(retime_smooth h).continuous.continuousAt.eventually hn] with y hy
    exact field_chain h (hy.differentiableAt (by simp)) j
  rw [(partial_germ he i).eq_of_nhds,partial_smul hw.differentiableAt
    (hd.comp x ((retime_smooth h).differentiable (by simp) x)),hw.deriv,
    field_chain h hd]
  unfold second normalSecondJet
  congr 1
  by_cases hj : j = 0
  · subst j
    rw [mul_right_comm]
    rfl
  have hz : (spatialDirection j) 0 = 0 := by
    simp [spatialDirection,Ne.symm hj]
  simp [hz]
end JSPPenrose.BrayHalf.Rounding
