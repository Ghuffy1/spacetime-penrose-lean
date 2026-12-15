import MinimalDirichletHessian
import IntrinsicOriginalDifferential

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OriginalHalfPatch
open Bundle FiberBundle Filter Manifold Set CoupledWarp IntrinsicFixedProfileSecondMap
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
variable {surf : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem normal_principal_factor_pos (data : SmoothInitialData M) (Z F : M → ℝ) (scale : ℝ)
    (hs : 0 < scale) (p : M) : 0 < 1 - correction data Z F scale hs p * slopeNormSq data F p := by
  let q := slopeNormSq data F p
  let t := height data Z F scale hs p
  let l := profileLapse scale t
  let d := 1+l^2*q
  let R := normSquareResponse (profileLapse scale) t q
  have hq : 0 ≤ q := slopeNormSq_nonneg _ _ _
  have hd : 0 < d := denominator_pos data Z F scale hs p
  have hR : 0 < R := normSquareResponse_pos _ (profileLapse_pos _) (profileLapse_monotone hs.le) _ _ hq
  have hb : (normSquareFluxWeight (profileLapse scale) t q)^2 = l^2/d := by
    change (l / Real.sqrt d)^2 = _
    rw [div_pow,Real.sq_sqrt hd.le]
  have hRval : R = 4 + profileSlope scale t * (1-d⁻¹) := by
    unfold R normSquareResponse
    rw [logarithmicSlope_profileLapse]
  change 0 < 1 - (((profileSlope scale t + 4) / R) * (normSquareFluxWeight (profileLapse scale) t q)^2) * q
  rw [hb]
  suffices h : 1 - (profileSlope scale t+4)/R*(l^2/d)*q = 4/(R*d) by
    rw [h]
    exact div_pos (by norm_num) (mul_pos hR hd)
  field_simp [hR.ne',hd.ne']
  have hrel : R*d = 4*d + profileSlope scale t*(d-1) := by
    rw [hRval]
    field_simp [hd.ne']
  dsimp only [d] at hrel ⊢
  nlinarith only [hrel]

private theorem normal_differential_sq (ν : surf.UnitNormalField data) (p : S) (F : M → ℝ)
    (hgrad : data.gradient F (surf.map p) =
      mvfderiv (I := 𝓡∂ 3) F (surf.map p) (ν.value p) • ν.value p) :
    (mvfderiv (I := 𝓡∂ 3) F (surf.map p) (ν.value p))^2 = slopeNormSq data F (surf.map p) := by
  unfold slopeNormSq
  rw [hgrad]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,(ν.isUnitNormal p).1]
  ring

theorem normal_hessian_zero_of_minimal_first_trace (ν : surf.UnitNormalField data) (p : S)
    (Z F : M → ℝ) (scale : ℝ) (hs : 0 < scale)
    (hF : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (surf.map y))
    (hDir : ∀ᶠ y in 𝓝 p, F (surf.map y) = 0)
    (hK : data.secondFundamentalForm (surf.map p) = 0) (hmin : ν.meanCurvature p = 0)
    (htrace : traceValue data Z F scale hs (surf.map p) = 0) :
    data.hessianTensor F (surf.map p) (ν.value p) (ν.value p) = 0 := by
  let x := surf.map p
  let n := ν.value p
  let a := mvfderiv (I := 𝓡∂ 3) F x n
  let H := data.hessianTensor F x n n
  let b := fluxWeight data Z F scale hs x
  let C := correction data Z F scale hs x
  let q := slopeNormSq data F x
  have hg : data.gradient F x = a • n :=
    ν.gradient_of_constant_surface_trace p F 0 (hF.self_of_nhds.mdifferentiableAt (by norm_num)) hDir
  have hq : a^2 = q := normal_differential_sq ν p F hg
  have hH : data.hessianTensor F x (data.gradient F x) (data.gradient F x) = q*H := by
    rw [hg,← hq]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,H]
    ring
  have hΔ : data.laplacian F x = H := by
    simpa only [hmin,mul_zero,add_zero] using ν.laplacian_of_constant_surface_trace p F 0 hF hDir
  have htrK : data.intrinsicTrace data.secondFundamentalForm x = 0 := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    unfold SmoothInitialData.intrinsicTrace
    rw [show data.secondFundamentalForm x = 0 from hK]
    rw [MetricContraction.trace_eq_sum _ (stdOrthonormalBasis ℝ (SpatialTangent x))]
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  have htK : data.secondFundamentalForm x (data.gradient F x) (data.gradient F x) = 0 := by
    rw [show data.secondFundamentalForm x = 0 from hK]
    rfl
  change data.intrinsicTrace data.secondFundamentalForm x + b*data.laplacian F x -
    C*(data.secondFundamentalForm x (data.gradient F x) (data.gradient F x) +
      b*data.hessianTensor F x (data.gradient F x) (data.gradient F x)) = 0 at htrace
  rw [htrK,htK,hH,hΔ,zero_add,zero_add] at htrace
  have held : (b*(1-C*q))*H = 0 := by linarith only [htrace]
  have hb : 0 < b := div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (denominator_pos data Z F scale hs x))
  exact (mul_eq_zero.mp held).resolve_left (mul_pos hb (normal_principal_factor_pos data Z F scale hs x)).ne'

theorem normal_height_derivative_of_minimal_first_trace (ν : surf.UnitNormalField data) (p : S)
    (Z F : M → ℝ) (scale : ℝ) (hs : 0 < scale)
    (hZ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (surf.map p))
    (hF : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (surf.map y))
    (hDir : ∀ᶠ y in 𝓝 p, F (surf.map y) = 0)
    (hK : data.secondFundamentalForm (surf.map p) = 0) (hmin : ν.meanCurvature p = 0)
    (htrace : traceValue data Z F scale hs (surf.map p) = 0) :
    let x := surf.map p
    let R := normSquareResponse (profileLapse scale) (height data Z F scale hs x) (slopeNormSq data F x)
    mvfderiv (I := 𝓡∂ 3) (height data Z F scale hs) x (ν.value p) =
      R⁻¹ * (4*mvfderiv (I := 𝓡∂ 3) Z x (ν.value p)) := by
  intro x R
  have hH := normal_hessian_zero_of_minimal_first_trace ν p Z F scale hs hF hDir hK hmin htrace
  have hg := ν.gradient_of_constant_surface_trace p F 0 (hF.self_of_nhds.mdifferentiableAt (by norm_num)) hDir
  rw [height_differential_of_two data Z F scale hs hZ hF.self_of_nhds,show data.gradient F x = _ from hg,
    map_smul,smul_eq_mul,hH,mul_zero,mul_zero,sub_zero]

theorem scalar_principal_normal_pairing (ν : surf.UnitNormalField data) (p : S)
    (Z F : M → ℝ) (scale : ℝ) (hs : 0 < scale)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (surf.map p))
    (hDir : ∀ᶠ y in 𝓝 p, F (surf.map y) = 0) :
    let x := surf.map p
    principalTensor data Z F scale hs x (data.gradient Z x) (ν.value p) =
      (1-correction data Z F scale hs x*slopeNormSq data F x) *
      mvfderiv (I := 𝓡∂ 3) Z x (ν.value p) := by
  intro x
  let n := ν.value p
  let a := mvfderiv (I := 𝓡∂ 3) F x n
  have hg : data.gradient F x = a • n := ν.gradient_of_constant_surface_trace p F 0 hF hDir
  have hq : a^2 = slopeNormSq data F x := normal_differential_sq ν p F hg
  have hcross : mvfderiv (I := 𝓡∂ 3) F x (data.gradient Z x) = a * mvfderiv (I := 𝓡∂ 3) Z x n := by
    rw [← data.gradient_pairing,hg,map_smul,_root_.smul_apply,smul_eq_mul,
      data.metric.symm x n (data.gradient Z x),data.gradient_pairing]
  change data.metric.inner x (data.gradient Z x) n - correction data Z F scale hs x *
    (mvfderiv (I := 𝓡∂ 3) F x (data.gradient Z x) * a) = _
  rw [data.gradient_pairing,hcross,← hq]
  ring

end JSPPenrose.OriginalHalfPatch
