import JSPPenrose.AMOuterAtCentre
import JSPPenrose.AMOuterDilationGraph

/-! Homogeneous fourth-power normalisation of the adapted graph jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def intensity (L : Plane) (g : Field) : ℝ :=
  localSize L g ^ 2 + d₃ (third g) (third g) + d₂ (hess (logNum L g) 0) (hess (logNum L g) 0)

theorem intensity_bound (L : Plane) (g : Field) : localSize L g ^ 2 ≤ intensity L g := by
  unfold intensity
  exact le_trans (le_add_of_nonneg_right (d₃_nonneg _)) (le_add_of_nonneg_right (d₂_nonneg _))

theorem line_smul (v : V₁) (z : SpatialPoint) (r : ℝ) : line v (r • z) = r * line v z := by
  simp only [line,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {f g : Field} {r : ℝ} {L : Plane} {x : SpatialPoint}

theorem residual_scale (hr : 0 < r) (p : SpatialPoint) :
    residual f x r L (p,dilateHeight r g p) = residual f x 1 L (r • p,g (r • p)) := by
  have he : affineMap x r L (p,dilateHeight r g p) = affineMap x 1 L (r • p,g (r • p)) := by
    ext k
    simp only [affineMap,vec_apply,dilateHeight,line_smul]
    field_simp
    <;> ring
  unfold residual
  rw [he]
  simp only [dilateHeight,line_smul]
  field_simp
  <;> ring

theorem Aligned.scaled (H : Aligned f x 1 L g) (hr : 0 < r) :
    Aligned f x r L (dilateHeight r g) := by
  have hh : Germ g (r • (0:SpatialPoint)) := by simpa using H.reg
  refine ⟨H.base,hr,H.plane,(germ_const _ _).mul (germ_dilate hh),?_,?_,?_⟩
  · simp [dilateHeight,H.height]
  · intro i; rw [pd_dilateHeight hr.ne' hh,smul_zero,H.flat]
  · have hc : ContinuousAt (fun z : SpatialPoint => r • z) 0 :=
      by fun_prop
    simp_rw [residual_scale hr]
    exact hc.eventually (by simpa using H.chart)

theorem Aligned.scaleY (H : Aligned f x 1 L g) (hr : 0 < r) :
    localY L (dilateHeight r g) = r • localY L g := by
  ext i
  refine (pd_congr (logNum_dilateHeight hr.ne' H.reg L) i).self_of_nhds.trans ?_
  have he : Germ (logNum L g) (r • (0:SpatialPoint)) := by simpa using H.log_germ
  rw [pd_dilate he,smul_zero]; rfl

theorem Aligned.scaleC (H : Aligned f x 1 L g) (hr : 0 < r) :
    hess (logNum L (dilateHeight r g)) 0 = r • r • hess (logNum L g) 0 := by
  ext i j
  refine (pd_congr (pd_congr (logNum_dilateHeight hr.ne' H.reg L) i) j).self_of_nhds.trans ?_
  exact congrFun (congrFun (hess_dilate r H.log_germ) i) j

theorem Aligned.intensity (H : Aligned f x 1 L g) (hr : 0 < r) :
    Curvature.intensity L (dilateHeight r g) = r^4 * Curvature.intensity L g := by
  unfold Curvature.intensity localSize localGrad localCurv
  simp only [H.scaleY hr,H.scaleC hr,hess_dilateHeight hr.ne' H.reg,
    third_dilateHeight hr.ne' H.reg,d₁_smul_left,d₁_smul_right,d₂_smul_left,
    d₂_smul_right,d₃_smul_left,d₃_smul_right]
  ring

theorem unit_scale {N : ℝ} (hn : 0 < N) : ∃ r : ℝ, 0 < r ∧ r^4 * N = 1 := by
  refine ⟨(Real.sqrt (Real.sqrt N))⁻¹,by positivity,?_⟩
  rw [inv_pow,show (4:ℕ) = 2*2 by decide,pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']

end JSPPenrose.AMOuter.Curvature
