module
public import JSPPenrose.SchwarzschildTimeGraph

@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set
open scoped Topology InnerProductSpace Gradient ContDiff

theorem smooth_coefficients {m : ℝ} (hm : 0 < m) {x : SpatialPoint} (hx : x ∈ exterior m) :
    ContDiffAt ℝ ∞ (spatialFactor m) x ∧ ContDiffAt ℝ ∞ (lapseSq m) x := by
  change m/2 < ‖x‖ at hx
  have hr : 0 < ‖x‖ := by linarith
  have hxne := norm_pos_iff.mp hr
  have hnorm : ContDiffAt ℝ ∞ (fun y : SpatialPoint => ‖y‖) x := contDiffAt_norm ℝ hxne
  have hφ : 0 < 1 + m/(2*‖x‖) := by positivity
  unfold spatialFactor lapseSq phi
  constructor <;> fun_prop (disch := first | positivity | assumption)

def connection (m : ℝ) (x : SpatialPoint) (V W : SpaceTime) : SpaceTime :=
  let B := spatialFactor m x
  let N := lapseSq m x
  let dB := fderiv ℝ (spatialFactor m) x
  let dN := fderiv ℝ (lapseSq m) x
  ((2*B)⁻¹ • (dB V.1 • W.1 + dB W.1 • V.1 - ⟪V.1,W.1⟫_ℝ • gradient (spatialFactor m) x +
    (V.2*W.2) • gradient (lapseSq m) x), (V.2*dN W.1 + W.2*dN V.1)/(2*N))

theorem metric_derivative {m : ℝ} (hm : 0 < m) {x : SpatialPoint} (hx : x ∈ exterior m)
    (v : SpatialPoint) (V W : SpaceTime) :
    fderiv ℝ (fun y => metric m y V W) x v =
      fderiv ℝ (spatialFactor m) x v * ⟪V.1,W.1⟫_ℝ - fderiv ℝ (lapseSq m) x v * V.2*W.2 := by
  obtain ⟨hB,hN⟩ := smooth_coefficients hm hx
  have h := ((hB.differentiableAt (by simp)).hasFDerivAt.mul_const ⟪V.1,W.1⟫_ℝ).sub
    (((hN.differentiableAt (by simp)).hasFDerivAt.mul_const V.2).mul_const W.2)
  simpa only [metric,sub_apply,smul_apply,Pi.sub_def,
    smul_eq_mul,mul_comm,mul_assoc,mul_left_comm] using
    congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L v) h.fderiv

/-- Koszul's coordinate formula for the Schwarzschild Levi-Civita coefficients. -/
theorem schwarzschild_koszul {m : ℝ} (hm : 0 < m) {x : SpatialPoint} (hx : x ∈ exterior m)
    (V W Z : SpaceTime) :
    2 * metric m x (connection m x V W) Z =
      fderiv ℝ (fun y => metric m y W Z) x V.1 +
      fderiv ℝ (fun y => metric m y V Z) x W.1 -
      fderiv ℝ (fun y => metric m y V W) x Z.1 := by
  obtain ⟨hB,hN,_,_⟩ := exterior_parameters hm hx
  rw [metric_derivative hm hx,metric_derivative hm hx,metric_derivative hm hx]
  simp only [metric,connection,real_inner_smul_left,inner_add_left,inner_sub_left,inner_gradient_left]
  field_simp
  ring

def hessian (H : SpatialPoint → ℝ) (x v w : SpatialPoint) :=
  fderiv ℝ (fun y => fderiv ℝ H y w) x v

def graphAcceleration (m : ℝ) (H : SpatialPoint → ℝ) (x v w : SpatialPoint) : SpaceTime :=
  fderiv ℝ (fun y => tangent H y w) x v + connection m x (tangent H x v) (tangent H x w)

theorem tangent_derivative {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hH : ContDiffAt ℝ 2 H x) (v w : SpatialPoint) :
    fderiv ℝ (fun y => tangent H y w) x v = (0,hessian H x v w) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ H) x := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hD.clm_apply (differentiableAt_const w)
  have h := (hasFDerivAt_const w x).prodMk hs.hasFDerivAt
  exact congrArg (fun L : SpatialPoint →L[ℝ] SpaceTime => L v) h.fderiv

/-- K(V,W) = -g(n,∇_V W) for the future unit normal on the spacelike cone. -/
theorem graph_second_fundamental_form {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ}
    {x : SpatialPoint} (hx : x ∈ exterior m) (hH : ContDiffAt ℝ 2 H x)
    (v w : SpatialPoint) :
    -metric m x (unitNormal m H x) (graphAcceleration m H x v w) =
      let G := connection m x (tangent H x v) (tangent H x w)
      normalScale m H x * lapseSq m x *
        (hessian H x v w + G.2 - fderiv ℝ H x G.1) := by
  obtain ⟨hB,_,_,_⟩ := exterior_parameters hm hx
  let G := connection m x (tangent H x v) (tangent H x w)
  have hac : graphAcceleration m H x v w = (G.1,hessian H x v w + G.2) := by
    rw [graphAcceleration,tangent_derivative hH]
    exact Prod.ext (zero_add _) rfl
  rw [hac]
  change -(spatialFactor m x * ⟪normalScale m H x • ((lapseSq m x / spatialFactor m x) • gradient H x), G.1⟫_ℝ -
      lapseSq m x * (normalScale m H x * 1) * (hessian H x v w + G.2)) = _
  simp only [real_inner_smul_left,inner_gradient_left,mul_one]
  change _ = normalScale m H x*lapseSq m x*(hessian H x v w+G.2-fderiv ℝ H x G.1)
  field_simp
  ring

end JSPPenrose.SchwarzschildGraph

