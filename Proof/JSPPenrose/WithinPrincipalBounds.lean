import JSPPenrose.FrozenWithinPrincipal

/-! The within-profile principal is symmetric and positive at every point of its closed region. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileWithin

noncomputable section
set_option maxHeartbeats 1400000

open Bundle FiberBundle Filter Manifold Set
open CoupledWarp
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem principalTensor_apply (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) (first second : SpatialTangent point) :
    principalTensor data region prescribed function scale hscale point first second =
      data.metric.inner point first second - correction data region prescribed function scale hscale point *
        mvfderivWithin (I := 𝓡∂ 3) function region point first * mvfderivWithin (I := 𝓡∂ 3) function region point second := by
  simp only [principalTensor, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_assoc]

theorem principalTensor_symmetric (data : SmoothInitialData M) (region : Set M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) (first second : SpatialTangent point) :
    principalTensor data region prescribed function scale hscale point first second =
      principalTensor data region prescribed function scale hscale point second first := by
  rw [principalTensor_apply, principalTensor_apply, data.metric.symm point first second]
  ring

theorem principalTensor_lower (data : SmoothInitialData M) (region : Set M) (Z F : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (x : M) (v : SpatialTangent x) :
    axialWeight data region Z F scale hs x * data.tangentNorm x v ^ 2 ≤
      principalTensor data region Z F scale hs x v v := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let X := slopeNormSq data region F x
  let h := height data region Z F scale hs x
  let l := profileLapse scale h
  let d := 1+l^2*X
  let r := normSquareResponse (profileLapse scale) h X
  let c := correction data region Z F scale hs x
  let a := axialWeight data region Z F scale hs x
  let n := data.tangentNorm x
  let z := data.gradientWithin region F x
  let df := mvfderivWithin (I:=𝓡∂ 3) F region x
  have hX : 0≤X := slopeNormSq_nonneg data region F x
  have hd : 0<d := denominator_pos data region Z F scale hs x
  have hr : 0<r := normSquareResponse_pos _ (profileLapse_pos _) (profileLapse_monotone hs.le) _ _ hX
  have hc : 0≤c := mul_nonneg (div_nonneg (by linarith only [(profileSlope_bounds hs.le h).1]) hr.le) (sq_nonneg _)
  have ha : 0<a := div_pos (by norm_num) (mul_pos hd hr)
  have comp : 1 - c*X=a := by
    have hflux : (normSquareFluxWeight (profileLapse scale) h X)^2=l^2/d := by
      change (l/Real.sqrt d)^2=_
      rw [div_pow,Real.sq_sqrt hd.le]
    have rr : r = 4+profileSlope scale h*(1-d⁻¹) := by unfold r normSquareResponse; rw [logarithmicSlope_profileLapse]
    change 1 - ((profileSlope scale h+4)/r*(normSquareFluxWeight (profileLapse scale) h X)^2)*X=4/(d*r)
    rw [hflux]
    field_simp [hr.ne',hd.ne']
    have rel : r*d=4*d+profileSlope scale h*(d-1) := by rw [rr]; field_simp [hd.ne']
    dsimp only [d] at rel ⊢
    nlinarith only [rel]
  have cX : c*X≤1 := by linarith only [comp,ha]
  have nn (v : SpatialTangent x) : 0≤n v := Real.sqrt_nonneg _
  have Cauchy (v w : SpatialTangent x) : |data.metric.inner x v w|≤n v*n w := by
    change |inner ℝ v w| ≤ data.tangentNorm x v * data.tangentNorm x w
    rw [data.tangentNorm_eq_bundle_norm,data.tangentNorm_eq_bundle_norm]
    exact abs_real_inner_le_norm v w
  have D (v : SpatialTangent x) : |df v|≤n z*n v := by
    change |mvfderivWithin (I:=𝓡∂ 3) F region x v|≤_
    rw [←data.gradientWithin_pairing]
    exact Cauchy z v
  have sq : n z ^2=X := data.tangentNorm_sq x z
  have product (v w : SpatialTangent x) : c*(|df v| * |df w|)≤c*X*(n v*n w) := by
    calc
      _ ≤ c*((n z*n v)*(n z*n w)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (D v) (D w) (abs_nonneg _) (mul_nonneg (nn z) (nn v))) hc
      _ = _ := by rw [←sq]; ring
  rw [principalTensor_apply,←data.tangentNorm_sq]
  change a*n v^2≤n v^2-c*df v*df v
  have lower := product v v
  rw [←pow_two, sq_abs] at lower
  calc
    _ = n v^2 - (c*X)*(n v*n v) := by rw [←comp]; ring
    _ ≤ n v^2 - c*df v*df v := by nlinarith only [lower]

theorem principalTensor_pos (data : SmoothInitialData M) (region : Set M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (point : M) (vector : SpatialTangent point) (hvector : vector ≠ 0) :
    0 < principalTensor data region prescribed function scale hscale point vector vector := by
  have hnorm : 0 < data.tangentNorm point vector := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [data.tangentNorm_eq_bundle_norm]
    exact norm_pos_iff.mpr hvector
  exact (mul_pos (axialWeight_pos data region prescribed function scale hscale point)
    (sq_pos_of_pos hnorm)).trans_le
      (principalTensor_lower data region prescribed function scale hscale point vector)

end

end JSPPenrose.IntrinsicFixedProfileWithin
