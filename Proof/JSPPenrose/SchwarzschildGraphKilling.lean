module
public import JSPPenrose.SchwarzschildGraphCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set Topology
open scoped Topology InnerProductSpace Gradient ContDiff

def originalMetric (m : ℝ) (H : SpatialPoint → ℝ) (x v w : SpatialPoint) :=
  metric m x (tangent H x v) (tangent H x w)

def shiftCovector (m : ℝ) (H : SpatialPoint → ℝ) (x v : SpatialPoint) :=
  -(lapseSq m x) * fderiv ℝ H x v

def shift (m : ℝ) (H : SpatialPoint → ℝ) (x : SpatialPoint) :=
  (-(lapseSq m x) / cone m H x) • gradient H x

def lapse (m : ℝ) (H : SpatialPoint → ℝ) (x : SpatialPoint) :=
  normalScale m H x * lapseSq m x

def timeVector : SpaceTime := (0,1)

/-- ADM splitting of the static time translation relative to the moving graph. -/
theorem time_splitting {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hc : 0 < cone m H x) :
    0 < lapse m H x ∧
    timeVector = tangent H x (shift m H x) + lapse m H x • unitNormal m H x ∧
    ∀ v, originalMetric m H x (shift m H x) v = shiftCovector m H x v := by
  obtain ⟨hB,hN,_,_⟩ := exterior_parameters hm hx
  let q := lapseSq m x * cone m H x / spatialFactor m x
  have hq : 0 < q := div_pos (mul_pos hN hc) hB
  have hn : normalScale m H x ^2 = q⁻¹ := by
    change (Real.sqrt q)⁻¹ ^2 = q⁻¹
    rw [inv_pow,Real.sq_sqrt hq.le]
  have hs : normalScale m H x^2 * (lapseSq m x)^2/(spatialFactor m x) =
      lapseSq m x / cone m H x := by rw [hn]; dsimp [q]; field_simp
  have he : fderiv ℝ H x (gradient H x) = ‖gradient H x‖^2 := by
    rw [←inner_gradient_left,real_inner_self_eq_norm_sq]
  have hcx : cone m H x = spatialFactor m x - lapseSq m x * ‖gradient H x‖^2 := rfl
  refine ⟨mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq)) hN,?_,?_⟩
  · apply Prod.ext
    · change 0 = _ • gradient H x + (normalScale m H x*lapseSq m x) •
          (normalScale m H x • ((lapseSq m x / spatialFactor m x) • gradient H x))
      rw [smul_smul,smul_smul,←add_smul]
      change 0 = (-(lapseSq m x)/cone m H x + _) • gradient H x
      have hzero : -(lapseSq m x)/cone m H x + (normalScale m H x*lapseSq m x*normalScale m H x)*
          (lapseSq m x/spatialFactor m x) = 0 := by linear_combination hs
      rw [hzero,zero_smul]
    · change 1 = (fderiv ℝ H x) (_ • gradient H x) + (normalScale m H x*lapseSq m x)*(normalScale m H x*1)
      rw [map_smul,he,smul_eq_mul]
      calc _ = (-(lapseSq m x)/cone m H x)*‖gradient H x‖^2 + (normalScale m H x)^2*(lapseSq m x) := by
                 rw [hn]; dsimp [q]; field_simp; linarith [hcx]
           _ = _ := by ring
  · intro v
    simp only [originalMetric,metric,tangent,shift,shiftCovector,real_inner_smul_left,map_smul,
      inner_gradient_left,he,smul_eq_mul]
    field_simp
    rw [hcx]; ring

private theorem derivH_differentiable {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hs : ContDiffAt ℝ 2 H x) (w : SpatialPoint) :
    DifferentiableAt ℝ (fun y => fderiv ℝ H y w) x :=
  ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const w)

private theorem hess_symm {H : SpatialPoint → ℝ} {x : SpatialPoint} (hs : ContDiffAt ℝ 2 H x)
    (v w : SpatialPoint) : hessian H x v w = hessian H x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ H) x := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold hessian
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp
  exact (hs.isSymmSndFDerivAt (by simp)).eq v w

private theorem induced_derivative {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hs : ContDiffAt ℝ 2 H x) (v w z : SpatialPoint) :
    fderiv ℝ (fun y => originalMetric m H y w z) x v =
      fderiv ℝ (fun y => metric m y (tangent H x w) (tangent H x z)) x v -
      lapseSq m x * (hessian H x v w * fderiv ℝ H x z + hessian H x v z * fderiv ℝ H x w) := by
  obtain ⟨hB,hN⟩ := smooth_coefficients hm hx
  have h := ((hB.differentiableAt (by simp)).hasFDerivAt.mul_const ⟪w,z⟫_ℝ).sub
    (((hN.differentiableAt (by simp)).hasFDerivAt.mul (derivH_differentiable hs w).hasFDerivAt).mul
      (derivH_differentiable hs z).hasFDerivAt)
  have he := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L v) h.fderiv
  rw [metric_derivative hm hx]
  unfold originalMetric metric tangent
  simp only [Pi.sub_def,Pi.mul_def,sub_apply,add_apply,smul_apply,smul_eq_mul] at he
  rw [he]
  unfold hessian; ring

private theorem beta_derivative {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hs : ContDiffAt ℝ 2 H x) (v w : SpatialPoint) :
    fderiv ℝ (fun y => shiftCovector m H y w) x v =
      -(fderiv ℝ (lapseSq m) x v)*fderiv ℝ H x w - lapseSq m x*hessian H x v w := by
  obtain ⟨_,hN⟩ := smooth_coefficients hm hx
  have h := (hN.differentiableAt (by simp)).hasFDerivAt.neg.mul (derivH_differentiable hs w).hasFDerivAt
  have he := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L v) h.fderiv
  simp only [Pi.mul_def,Pi.neg_def,neg_apply,add_apply,smul_apply,smul_eq_mul] at he
  unfold shiftCovector; rw [he]; unfold hessian; ring

/-- Coordinate Koszul identity for the graph immersion. -/
theorem graph_koszul {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hs : ContDiffAt ℝ 2 H x) (v w z : SpatialPoint) :
    2*metric m x (graphAcceleration m H x v w) (tangent H x z) =
      fderiv ℝ (fun y => originalMetric m H y w z) x v +
      fderiv ℝ (fun y => originalMetric m H y v z) x w -
      fderiv ℝ (fun y => originalMetric m H y v w) x z := by
  rw [induced_derivative hm hx hs,induced_derivative hm hx hs,induced_derivative hm hx hs]
  have h := schwarzschild_koszul hm hx (tangent H x v) (tangent H x w) (tangent H x z)
  simp only [tangent] at h ⊢
  rw [graphAcceleration,tangent_derivative hs]
  simp only [metric,tangent,Prod.fst_add,Prod.snd_add,zero_add] at h ⊢
  rw [hess_symm hs w v,hess_symm hs z v,hess_symm hs z w]
  linear_combination h

private theorem beta_koszul {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hs : ContDiffAt ℝ 2 H x) (v w : SpatialPoint) :
    2*metric m x (graphAcceleration m H x v w) timeVector =
      fderiv ℝ (fun y => shiftCovector m H y w) x v + fderiv ℝ (fun y => shiftCovector m H y v) x w := by
  rw [beta_derivative hm hx hs,beta_derivative hm hx hs,graphAcceleration,tangent_derivative hs]
  have h := schwarzschild_koszul hm hx (tangent H x v) (tangent H x w) timeVector
  rw [metric_derivative hm hx,metric_derivative hm hx,metric_derivative hm hx] at h
  simp only [timeVector,metric,inner_zero_right,map_zero,tangent,Prod.fst_add,Prod.snd_add,zero_add] at h ⊢
  rw [hess_symm hs w v]
  linear_combination h

/-- The coordinate Lie derivative in shift-covector form, with the three
metric first jets accounting for the induced Levi-Civita connection. -/
def shiftLie (g : SpatialPoint → SpatialPoint → SpatialPoint → ℝ)
    (β : SpatialPoint → SpatialPoint → ℝ) (x X v w : SpatialPoint) :=
  fderiv ℝ (fun y => β y w) x v + fderiv ℝ (fun y => β y v) x w -
  (fderiv ℝ (fun y => g y w X) x v + fderiv ℝ (fun y => g y v X) x w -
    fderiv ℝ (fun y => g y v w) x X)

theorem stationary_recovers_graph_K {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hc : 0 < cone m H x) (hs : ContDiffAt ℝ 2 H x)
    (K : SpatialPoint → SpatialPoint → ℝ)
    (hK : ∀ v w, shiftLie (originalMetric m H) (shiftCovector m H) x (shift m H x) v w +
      2*lapse m H x*K v w = 0) (v w : SpatialPoint) :
    K v w = - metric m x (unitNormal m H x) (graphAcceleration m H x v w) := by
  obtain ⟨hu,ht,_⟩ := time_splitting hm hx (H := H) hc
  have hk := hK v w
  unfold shiftLie at hk
  rw [←beta_koszul hm hx hs,←graph_koszul hm hx hs,ht] at hk
  let a := graphAcceleration m H x v w
  let n := unitNormal m H x
  let b := tangent H x (shift m H x)
  let u := lapse m H x
  have hlin : metric m x a (b+u • n) = metric m x a b + u*metric m x n a := by
    simp only [metric,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,inner_add_right,
      real_inner_smul_right,smul_eq_mul]
    rw [real_inner_comm n.1 a.1]
    ring
  change 2*metric m x a (b+u • n) - 2*metric m x a b + 2*u*K v w = 0 at hk
  rw [hlin] at hk
  change K v w = -metric m x n a
  apply mul_left_cancel₀ (show u ≠ 0 from hu.ne')
  nlinarith only [hk]

end JSPPenrose.SchwarzschildGraph

