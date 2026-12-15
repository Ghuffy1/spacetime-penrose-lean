import FrozenWithinFields
import JSPPenrose.ContinuousIntrinsicWeightedForm

/-! The frozen principal form is uniformly elliptic on the closed cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open Bundle Filter Manifold Set CoupledWarp ManifoldMixedGraph
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
private theorem cut_principal_bounds (data : SmoothInitialData M) (Z F : M → ℝ) (scale : ℝ)
    (hs : 0<scale) (x : M) :
    (∀ v w : SpatialTangent x, |principalTensor data Z F scale hs x v w| ≤
      2*(data.tangentNorm x v*data.tangentNorm x w)) ∧
    ∀ v : SpatialTangent x, axialWeight data Z F scale hs x * data.tangentNorm x v^2 ≤
      principalTensor data Z F scale hs x v v := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let X := slopeNormSq data F x
  let h := height data Z F scale hs x
  let l := profileLapse scale h
  let d := 1+l^2*X
  let r := normSquareResponse (profileLapse scale) h X
  let c := correction data Z F scale hs x
  let a := axialWeight data Z F scale hs x
  let n := data.tangentNorm x
  let z := data.gradient F x
  let df := mvfderiv (I:=𝓡∂ 3) F x
  have hX : 0≤X := slopeNormSq_nonneg _ _ _
  have hd : 0<d := denominator_pos data Z F scale hs x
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
    change |mvfderiv (I:=𝓡∂ 3) F x v|≤_
    rw [←data.gradient_pairing]
    exact Cauchy z v
  have sq : n z ^2=X := data.tangentNorm_sq x z
  have product (v w : SpatialTangent x) : c*(|df v| * |df w|)≤c*X*(n v*n w) := by
    calc
      _ ≤ c*((n z*n v)*(n z*n w)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (D v) (D w) (abs_nonneg _) (mul_nonneg (nn z) (nn v))) hc
      _ = _ := by rw [←sq]; ring
  constructor
  · intro v w
    rw [principalTensor_apply]
    change |data.metric.inner x v w-c*df v*df w|≤_
    calc
      _ ≤ |data.metric.inner x v w| + |c*df v*df w| := abs_sub _ _
      _ ≤ 2*(n v*n w) := by
        simp only [abs_mul,abs_of_nonneg hc]
        nlinarith only [Cauchy v w,product v w,mul_le_mul_of_nonneg_right cX (mul_nonneg (nn v) (nn w))]
  · intro v
    rw [principalTensor_apply,←data.tangentNorm_sq]
    change a*n v^2≤n v^2-c*df v*df v
    have lower := product v v
    rw [←pow_two, sq_abs] at lower
    calc
      _ = n v^2 - (c*X)*(n v*n v) := by rw [←comp]; ring
      _ ≤ n v^2 - c*df v*df v := by nlinarith only [lower]

omit [T2Space M] in
theorem exists_closed_input_principal_bounds (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ∃ upper ≥ 0, ∃ lower > 0,
      (∀ point ∈ interior region, ∀ first second : SpatialTangent point,
        |4 * conformalWeight data prescribed function scale hscale point *
            principalTensor data prescribed function scale hscale point first second| ≤
          upper * data.tangentNorm point first * data.tangentNorm point second) ∧
      ∀ point ∈ interior region, ∀ vector : SpatialTangent point,
        lower * data.tangentNorm point vector ^ 2 ≤
          4 * conformalWeight data prescribed function scale hscale point *
            principalTensor data prescribed function scale hscale point vector vector := by
  have hfields := IntrinsicFixedProfileWithin.scalar_fields_contMDiffOn_one
    data region hunique prescribed function scale hscale hprescribed hfunction
  let weight := IntrinsicFixedProfileWithin.conformalWeight data region prescribed function scale hscale
  let axial := IntrinsicFixedProfileWithin.axialWeight data region prescribed function scale hscale
  have hu : ContinuousOn weight region := hfields.1.continuousOn
  have hl : ContinuousOn (fun point => 4 * weight point * axial point) region :=
    (continuousOn_const.mul hu).mul hfields.2.1.continuousOn
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hu
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hl (fun point _ =>
    mul_pos (mul_pos (by norm_num)
      (IntrinsicFixedProfileWithin.conformalWeight_pos data region prescribed function scale hscale point))
      (IntrinsicFixedProfileWithin.axialWeight_pos data region prescribed function scale hscale point))
  let upper := 8 * max 0 bound
  have hweightBound (point : M) (hp : point ∈ interior region) :
      conformalWeight data prescribed function scale hscale point ≤ max 0 bound := by
    have h : weight point ≤ max 0 bound := (le_abs_self (weight point)).trans ((hbound point (interior_subset hp)).trans (le_max_right _ _))
    simpa only [weight, (IntrinsicFixedProfileWithin.fields_eq_of_mem_interior
      data region prescribed function scale hscale hp).2.1] using h
  refine ⟨upper, mul_nonneg (by norm_num) (le_max_left _ _), lower, hlower, ?_, ?_⟩
  · intro point hp first second
    have hA := (cut_principal_bounds data prescribed function scale hscale point).1 first second
    have hnorm := mul_nonneg (data.tangentNorm_nonneg point first) (data.tangentNorm_nonneg point second)
    have hw := (conformalWeight_pos data prescribed function scale hscale point).le
    calc
      _ = (4 * conformalWeight data prescribed function scale hscale point) *
          |principalTensor data prescribed function scale hscale point first second| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hw)]
      _ ≤ (4 * conformalWeight data prescribed function scale hscale point) *
          (2*(data.tangentNorm point first * data.tangentNorm point second)) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hw)
      _ ≤ upper * data.tangentNorm point first * data.tangentNorm point second := by
        dsimp only [upper]
        nlinarith only [mul_le_mul_of_nonneg_right (hweightBound point hp) hnorm]
  · intro point hp vector
    have hA := (cut_principal_bounds data prescribed function scale hscale point).2 vector
    have hw := mul_pos (by norm_num : (0 : ℝ) < 4) (conformalWeight_pos data prescribed function scale hscale point)
    have hfieldsEq := IntrinsicFixedProfileWithin.fields_eq_of_mem_interior
      data region prescribed function scale hscale hp
    have hlowerPoint : lower ≤ 4 * conformalWeight data prescribed function scale hscale point *
        axialWeight data prescribed function scale hscale point := by
      simpa only [weight, axial, hfieldsEq.2.1, hfieldsEq.2.2.1] using hlowerBound point (interior_subset hp)
    calc
      _ ≤ (4 * conformalWeight data prescribed function scale hscale point *
          axialWeight data prescribed function scale hscale point) * data.tangentNorm point vector ^ 2 :=
        mul_le_mul_of_nonneg_right hlowerPoint (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hA hw.le]

theorem exists_closed_input_weightedCoefficient (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region) :
    ∃ coefficient : ContinuousIntrinsicWeightedCoefficient data (interior region),
      coefficient.tensor = principalTensor data prescribed function scale hscale ∧
      coefficient.weight = conformalWeight data prescribed function scale hscale := by
  obtain ⟨upper, hupper, lower, hlower, hbound, hcoercive⟩ :=
    exists_closed_input_principal_bounds data region hcompact hunique prescribed function scale hscale hprescribed hfunction
  have hZ (point : M) (hp : point ∈ interior region) :=
    (hprescribed point (interior_subset hp)).contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  have hf (point : M) (hp : point ∈ interior region) :=
    (hfunction point (interior_subset hp)).contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  exact ⟨{
    tensor := principalTensor data prescribed function scale hscale
    weight := conformalWeight data prescribed function scale hscale
    tensor_continuous := fun point hp =>
      (principalTensor_contMDiffAt_one data prescribed function scale hscale (hZ point hp) (hf point hp)).of_le (by norm_num)
    weight_continuous_at := fun point hp =>
      (scalar_fields_contMDiffAt_one data prescribed function scale hscale (hZ point hp) (hf point hp)).1.continuousAt
    upper := upper
    upper_nonneg := hupper
    upper_bound := hbound
    lower := lower
    lower_pos := hlower
    lower_bound := hcoercive
  }, rfl, rfl⟩

end JSPPenrose.IntrinsicFixedProfileSecondMap
