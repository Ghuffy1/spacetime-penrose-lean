import JSPPenrose.AMOuterFoldChart
import JSPPenrose.FullMetricPrincipalPart

/-! Directional derivatives of the collar retiming map. -/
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

def scale (d : ℝ) (i : SpatialIndex) : ℝ := if i = 0 then d else 1

theorem retime_smooth (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (retime φ) :=
  contDiff_id.add (((h.comp (EuclideanSpace.proj (𝕜:=ℝ) (0 : SpatialIndex)).contDiff).sub
    (EuclideanSpace.proj (𝕜:=ℝ) (0 : SpatialIndex)).contDiff).smul contDiff_const)

theorem retime_derivative (h : ContDiff ℝ ∞ φ) (x : SpatialPoint) (i : SpatialIndex) :
    fderiv ℝ (retime φ) x (spatialDirection i) =
      scale (deriv φ (x 0)) i • spatialDirection i := by
  let P := EuclideanSpace.proj (𝕜:=ℝ) (0 : SpatialIndex)
  have hj := (((h.differentiable (by simp) (P x)).hasFDerivAt.comp x P.hasFDerivAt).sub
    P.hasFDerivAt).smul_const e₀
  have he := ((hasFDerivAt_id x).add hj).fderiv
  rw [show retime φ = id + (fun y => (φ ∘ P - P) y • e₀) from rfl,he]
  simp only [add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    sub_apply,ContinuousLinearMap.comp_apply,fderiv_eq_deriv_mul]
  by_cases hi : i = 0
  · subst i
    simp [scale,P,spatialDirection]
    module
  have hz : P (spatialDirection i) = 0 := by
    simp [P,spatialDirection,Ne.symm hi]
  simp [hz,scale,hi]

theorem field_chain (h : ContDiff ℝ ∞ φ) (hG : DifferentiableAt ℝ G (retime φ x))
    (i : SpatialIndex) :
    tensorPartialDerivative i (G ∘ retime φ) x =
      scale (deriv φ (x 0)) i • tensorPartialDerivative i G (retime φ x) := by
  have hd := (retime_smooth h).differentiable (by simp) x
  rw [tensorPartialDerivative_eq_fderiv (hG.comp x hd),
    tensorPartialDerivative_eq_fderiv hG,fderiv_comp _ hG hd,
    ContinuousLinearMap.comp_apply,retime_derivative h,map_smul]

theorem partial_smooth (hG : ContDiffAt ℝ ∞ G x) (i : SpatialIndex) :
    ContDiffAt ℝ ∞ (tensorPartialDerivative i G) x := by
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro k
  have h := (tensorEntryMap j k).contDiff.contDiffAt.comp x hG
  exact (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem partial_germ (h : A =ᶠ[𝓝 x] G) (i : SpatialIndex) :
    tensorPartialDerivative i A =ᶠ[𝓝 x] tensorPartialDerivative i G := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  ext j k
  exact partialDerivative_congr (hy.mono fun z hz => by simp only [hz]) i
end JSPPenrose.BrayHalf.Rounding
