module

public import JSPPenrose.ShearedInteriorChart
public import JSPPenrose.LocalSmoothInverse
public import JSPPenrose.AxisAligningIsometry
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.SmoothCoordinateChart

open Filter Set Matrix Manifold
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix.Norms.Elementwise

private def normalBilinear (g : TensorField) (x : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex,
    (EuclideanSpace.proj i).smulRight ((EuclideanSpace.proj j).smulRight
      (WithLp.toLp 2 fun k => -coordinateChristoffel g x k i j))

private theorem normalBilinear_component (g : TensorField) (x : SpatialPoint)
    (i j k : SpatialIndex) :
    normalBilinear g x (spatialDirection i) (spatialDirection j) k =
      -coordinateChristoffel g x k i j := by
  simp [normalBilinear,spatialDirection,Finset.sum_ite_eq']

private def normalParam (g : TensorField) (x y : SpatialPoint) : SpatialPoint :=
  x+y+(1/2:ℝ) • normalBilinear g x y y

private def normalParamDeriv (g : TensorField) (x y : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  ContinuousLinearMap.id ℝ SpatialPoint + (1/2:ℝ) •
    (normalBilinear g x y + (normalBilinear g x).flip y)

private theorem normalParam_hasFDerivAt (g : TensorField) (x y : SpatialPoint) :
    HasFDerivAt (normalParam g x) (normalParamDeriv g x y) y := by
  have hdiag := ((normalBilinear g x).hasFDerivAt.clm_apply (hasFDerivAt_id y))
  apply ((hasFDerivAt_id y).const_add x).add
  exact hdiag.const_smul (1/2:ℝ)

private theorem normalParam_contDiff (g : TensorField) (x : SpatialPoint) :
    ContDiff ℝ ∞ (normalParam g x) := by
  exact (contDiff_const.add contDiff_id).add ((contDiff_const (c := (1/2:ℝ))).smul ((normalBilinear g x).contDiff.clm_apply contDiff_id))

private theorem normalParam_zero (g : TensorField) (x : SpatialPoint) :
    normalParam g x 0 = x := by simp [normalParam]

private theorem normalParamDeriv_zero (g : TensorField) (x : SpatialPoint) :
    normalParamDeriv g x 0 = ContinuousLinearMap.id ℝ SpatialPoint := by
  ext v i
  simp [normalParamDeriv]

private theorem jacobian_partial (g : TensorField) (x : SpatialPoint) (i j k : SpatialIndex)
    (hsym : ∀ a d e, coordinateChristoffel g x a d e = coordinateChristoffel g x a e d) :
    partialDerivative i (fun y => BoundaryShear.derivativeMatrix (normalParamDeriv g x y) k j) 0 =
      -coordinateChristoffel g x k i j := by
  let P := (EuclideanSpace.proj k : SpatialPoint →L[ℝ] ℝ)
  let L := P.comp ((normalBilinear g x).flip (spatialDirection j) + normalBilinear g x (spatialDirection j))
  have heq : (fun y => BoundaryShear.derivativeMatrix (normalParamDeriv g x y) k j) =
      fun y => (spatialDirection j) k + (1/2:ℝ)*L y := by
    funext y
    simp [normalParamDeriv,BoundaryShear.derivativeMatrix_apply,L,P,spatialDirection,mul_add]
  rw [heq]
  have h := (((L.hasFDerivAt (x := (0:SpatialPoint))).const_mul (1/2:ℝ)).const_add ((spatialDirection j) k)).fderiv
  unfold partialDerivative
  rw [h]
  change (1/2:ℝ)*((normalBilinear g x (spatialDirection i) (spatialDirection j)) k + (normalBilinear g x (spatialDirection j) (spatialDirection i)) k) = _
  rw [normalBilinear_component,normalBilinear_component,hsym k j i]
  ring


private def normalJac (g : TensorField) (x y : SpatialPoint) : CovariantTensor :=
  BoundaryShear.derivativeMatrix (normalParamDeriv g x y)

private theorem normalJac_zero (g : TensorField) (x : SpatialPoint) :
    normalJac g x 0 = 1 := by
  ext i j
  simp [normalJac,normalParamDeriv_zero,BoundaryShear.derivativeMatrix_apply,Matrix.one_apply,PiLp.single_apply]

private theorem normalJac_smooth (g : TensorField) (x : SpatialPoint) (i j : SpatialIndex) :
    ContDiff ℝ ∞ (fun y => normalJac g x y i j) := by
  change ContDiff ℝ ∞ (fun y => BoundaryShear.derivativeMatrix (normalParamDeriv g x y) i j)
  simp only [BoundaryShear.derivativeMatrix_apply,normalParamDeriv,_root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.flip_apply]
  fun_prop

private theorem normal_pullback_partial_zero (g : TensorField) (x : SpatialPoint)
    (hg : g x = 1) (hreg : DifferentiableAt ℝ g x)
    (hsym : ∀ y i j, g y i j = g y j i)
    (i j k : SpatialIndex) :
    partialDerivative k (fun y => ((normalJac g x y)ᵀ * g (normalParam g x y) * normalJac g x y) i j) 0 = 0 := by
  let J := normalJac g x
  let P := normalParam g x
  have hP : HasFDerivAt P (ContinuousLinearMap.id ℝ SpatialPoint) 0 := by
    rw [← normalParamDeriv_zero g x]; exact normalParam_hasFDerivAt g x 0
  have hJ (m n : SpatialIndex) : DifferentiableAt ℝ (fun y => J y m n) 0 :=
    (normalJac_smooth g x m n).differentiable (by simp) _
  have he (m n : SpatialIndex) : DifferentiableAt ℝ (fun y => g y m n) x :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hreg m) n
  have hc (m n : SpatialIndex) : DifferentiableAt ℝ (fun y => g (P y) m n) 0 :=
    ((show DifferentiableAt ℝ (fun y => g y m n) (P 0) by rw [show P 0=x from normalParam_zero g x]; exact he m n).comp 0 hP.differentiableAt)
  have hc' (m n : SpatialIndex) : partialDerivative k (fun y => g (P y) m n) 0 =
      partialDerivative k (fun y => g y m n) x := by
    have hval := (show HasFDerivAt (fun y => g y m n) (fderiv ℝ (fun y => g y m n) x) (P 0) by
      rw [show P 0=x from normalParam_zero g x]; exact (he m n).hasFDerivAt).comp 0 hP
    exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection k)) hval.fderiv
  have hCsym (a b c : SpatialIndex) : coordinateChristoffel g x a b c = coordinateChristoffel g x a c b := by
    unfold coordinateChristoffel
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [show (fun y => g y b l) = (fun y => g y l b) from funext (fun y => hsym y b l),
      show (fun y => g y c l) = (fun y => g y l c) from funext (fun y => hsym y c l),
      show (fun y => g y b c) = (fun y => g y c b) from funext (fun y => hsym y b c)]
    ring
  have hJ' (m n : SpatialIndex) : partialDerivative k (fun y => J y m n) 0 =
      -coordinateChristoffel g x m k n := jacobian_partial g x k n m hCsym
  let E := fun m n y => J y m i * g (P y) m n * J y n j
  have hE (m n : SpatialIndex) : DifferentiableAt ℝ (E m n) 0 := ((hJ m i).mul (hc m n)).mul (hJ n j)
  have hE' (m n : SpatialIndex) : partialDerivative k (E m n) 0 =
      ((-coordinateChristoffel g x m k i) * (1 : CovariantTensor) m n +
        (1 : CovariantTensor) m i * partialDerivative k (fun y => g y m n) x) * (1 : CovariantTensor) n j +
      (1 : CovariantTensor) m i * (1 : CovariantTensor) m n * (-coordinateChristoffel g x n k j) := by
    unfold E
    rw [partialDerivative_mul (f := fun y => J y m i*g (P y) m n) ((hJ m i).mul (hc m n)) (hJ n j) k,
      partialDerivative_mul (hJ m i) (hc m n) k,hc',hJ',hJ']
    simp only [J,P,normalParam_zero,normalJac_zero,hg]
  have heq (y : SpatialPoint) : ((normalJac g x y)ᵀ * g (normalParam g x y) * normalJac g x y) i j =
      ∑ n, ∑ m, E m n y := by simp [E,J,P,Matrix.mul_apply,Finset.sum_mul]
  simp_rw [heq]
  rw [partialDerivative_sum Finset.univ (fun n _ => DifferentiableAt.fun_sum fun m _ => hE m n) k]
  simp_rw [partialDerivative_sum Finset.univ (fun m _ => hE m _) k,hE']
  simp only [add_mul,Finset.sum_add_distrib]
  simp only [Matrix.one_apply,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold coordinateChristoffel
  simp only [hg,inv_one,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have fac (a b c : SpatialIndex) : partialDerivative a (fun y => g y b c) x = partialDerivative a (fun y => g y c b) x :=
    congrArg (fun f : SpatialPoint → ℝ => partialDerivative a f x) (funext fun y => hsym y b c)
  linarith only [fac k i j,fac i j k,fac j i k]


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A quadratic change of any metric-normalized chart kills the complete
first metric jet. Its first derivative is the identity at the center, so
it preserves the derivatives of all differentiable scalar fields there. -/
theorem exists_metric_normal_rechart (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (hg : c.metricInCoordinates data x = 1) :
    ∃ chart : SmoothCoordinateChart M,
      chart.chart.source ⊆ c.chart.source ∧ (0 : SpatialPoint) ∈ chart.chart.target ∧
      chart.chart.symm 0 = c.chart.symm x ∧ chart.metricInCoordinates data 0 = 1 ∧
      fderiv ℝ (chart.metricInCoordinates data) 0 = 0 ∧
      ∀ f : M → ℝ, DifferentiableAt ℝ (f ∘ c.chart.symm) x →
        fderiv ℝ (f ∘ chart.chart.symm) 0 = fderiv ℝ (f ∘ c.chart.symm) x := by
  let g := c.metricInCoordinates data
  let P := normalParam g x
  have hP : HasFDerivAt P ((ContinuousLinearEquiv.refl ℝ SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint) 0 := by
    rw [show ((ContinuousLinearEquiv.refl ℝ SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint) =
      normalParamDeriv g x 0 from (normalParamDeriv_zero g x).symm]
    exact normalParam_hasFDerivAt g x 0
  obtain ⟨e,h₀,_,hP',hf,hi⟩ := exists_smooth_local_inverse isOpen_univ
    (normalParam_contDiff g x).contDiffOn (mem_univ (0 : SpatialPoint))
    (ContinuousLinearEquiv.refl ℝ SpatialPoint) hP
  let b := c.changeCoordinates e hf hi
  have h0 : e 0 = x := by rw [hP']; exact normalParam_zero g x
  have ht : 0 ∈ b.chart.target := ⟨h₀,show e 0 ∈ c.chart.target by rwa [h0]⟩
  have hinv : b.chart.symm 0 = c.chart.symm x := congrArg c.chart.symm h0
  have hmetric : b.metricInCoordinates data =ᶠ[𝓝 0] fun y =>
      (normalJac g x y)ᵀ * g (P y) * normalJac g x y := by
    filter_upwards [b.chart.open_target.mem_nhds ht] with y hy
    rw [c.changeCoordinates_metric data e hf hi hy,hP',(normalParam_hasFDerivAt g x y).fderiv]
    rfl
  have hb : b.metricInCoordinates data 0 = 1 := by
    rw [hmetric.eq_of_nhds,normalJac_zero,show P 0=x from normalParam_zero g x,show g x=1 from hg]
    simp
  refine ⟨b,fun _ h => h.1,ht,hinv,hb,?_,?_⟩
  · let G := b.metricInCoordinates data
    have hG : DifferentiableAt ℝ G 0 := (b.metricInCoordinates_contDiffAt data ht).differentiableAt (by simp)
    have hentry (i j k : SpatialIndex) : (fderiv ℝ G 0 (spatialDirection k)) i j = 0 := by
      let ev := tensorEntryMap i j
      have h := (ev.hasFDerivAt.comp 0 hG.hasFDerivAt).fderiv
      have heq : partialDerivative k (fun y => G y i j) 0 =
          (fderiv ℝ G 0 (spatialDirection k)) i j :=
        congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection k)) h
      rw [← heq]
      have heq' : (fun y => G y i j) =ᶠ[𝓝 0] fun y =>
          ((normalJac g x y)ᵀ * g (P y) * normalJac g x y) i j :=
        hmetric.mono fun _ h => congrFun (congrFun h i) j
      unfold partialDerivative
      rw [heq'.fderiv_eq]
      exact normal_pullback_partial_zero g x hg
        ((c.metricInCoordinates_contDiffAt data hx).differentiableAt (by simp))
        (c.metricInCoordinates_symmetric data) i j k
    have hdir (k : SpatialIndex) : fderiv ℝ G 0 (spatialDirection k) = 0 := by
      ext i j; exact hentry i j k
    apply ContinuousLinearMap.ext
    intro v
    have hsplit : v = ∑ k, v k • spatialDirection k := by
      ext i; simp [spatialDirection,Finset.sum_apply,Pi.single_apply]
    change fderiv ℝ G 0 v = 0
    conv_lhs => rw [hsplit]
    simp [hdir]
  · intro f hfd
    change fderiv ℝ ((f ∘ c.chart.symm) ∘ (e : SpatialPoint → SpatialPoint)) 0 = _
    rw [hP',fderiv_comp 0 (by simpa only [P,normalParam_zero] using hfd) hP.differentiableAt,hP.fderiv]
    simp [P,normalParam_zero]


private theorem exists_linear_rechart_at (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (L : SpatialPoint ≃L[ℝ] SpatialPoint) :
    ∃ chart : SmoothCoordinateChart M, chart.chart.source ⊆ c.chart.source ∧
      (0 : SpatialPoint) ∈ chart.chart.target ∧ chart.chart.symm 0 = c.chart.symm x ∧
      chart.metricInCoordinates data 0 = (BoundaryShear.derivativeMatrix L)ᵀ *
          c.metricInCoordinates data x * BoundaryShear.derivativeMatrix L ∧
      ∀ f : M → ℝ, DifferentiableAt ℝ (f ∘ c.chart.symm) x →
        HasFDerivAt (f ∘ chart.chart.symm) ((fderiv ℝ (f ∘ c.chart.symm) x).comp L.toContinuousLinearMap) 0 := by
  let P := fun y => L y + x
  have hd : HasFDerivAt P (L : SpatialPoint →L[ℝ] SpatialPoint) 0 := L.toContinuousLinearMap.hasFDerivAt.add_const x
  obtain ⟨e,hzero,_,hP,hf,hi⟩ := exists_smooth_local_inverse isOpen_univ
    (L.contDiff.add contDiff_const).contDiffOn (mem_univ (0:SpatialPoint)) L hd
  let b := c.changeCoordinates e hf hi
  have he : e 0 = x := by rw [hP]; simp
  have ht : 0 ∈ b.chart.target := ⟨hzero,show e 0 ∈ c.chart.target by rwa [he]⟩
  refine ⟨b,fun _ h => h.1,ht,congrArg c.chart.symm he,?_,?_⟩
  · rw [c.changeCoordinates_metric data e hf hi ht,he,hP,hd.fderiv]
  · intro f hfd
    change HasFDerivAt ((f ∘ c.chart.symm) ∘ (e : SpatialPoint → SpatialPoint)) _ 0
    rw [hP]
    exact (show HasFDerivAt (f ∘ c.chart.symm) (fderiv ℝ (f ∘ c.chart.symm) x) (P 0) by
      simpa [P] using hfd.hasFDerivAt).comp 0 hd

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem exists_metric_whitener (G : CovariantTensor) (hG : G.PosDef) :
    ∃ L : SpatialPoint ≃L[ℝ] SpatialPoint,
      (BoundaryShear.derivativeMatrix L)ᵀ * G * BoundaryShear.derivativeMatrix L = 1 := by
  let U := (IsStrictlyPositive.isUnit_cfcSqrt G hG.isStrictlyPositive).unit
  let B : CovariantTensor := (↑(U⁻¹) : CovariantTensor)
  let op := Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)
  let L := ContinuousLinearEquiv.ofUnit (Units.map op.toMonoidHom U⁻¹)
  refine ⟨L,?_⟩
  have hJ : BoundaryShear.derivativeMatrix L = B := by
    ext i j
    rw [BoundaryShear.derivativeMatrix_apply]
    change Elliptic.matrixCLM B (spatialDirection j) i = _
    simp [Elliptic.matrixCLM_apply,spatialDirection]
  have hU : (↑U : CovariantTensor) = CFC.sqrt G := IsUnit.unit_spec _
  have hB : (↑U : CovariantTensor)*B = 1 := U.mul_inv
  have hself : (↑U : CovariantTensor)ᵀ = U := by
    rw [hU]
    have hstar := (CFC.sqrt_nonneg G).star_eq
    ext i j
    exact congrFun (congrFun hstar i) j
  have hfact : G = (↑U : CovariantTensor)ᵀ * U := by
    rw [hself,hU,CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
  rw [hJ,hfact,← Matrix.mul_assoc,← Matrix.transpose_mul,Matrix.mul_assoc,hB]
  simp

private theorem orthogonal_metric_change (O : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint) :
    (BoundaryShear.derivativeMatrix O.toContinuousLinearEquiv.toContinuousLinearMap)ᵀ * 1 *
      BoundaryShear.derivativeMatrix O.toContinuousLinearEquiv.toContinuousLinearMap = 1 := by
  rw [Matrix.mul_one]
  ext i j
  have h := O.inner_map_map (spatialDirection i) (spatialDirection j)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,BoundaryShear.derivativeMatrix_apply]
  rw [PiLp.inner_apply,PiLp.inner_apply] at h
  simpa [spatialDirection,Pi.single_apply,Matrix.one_apply,Real.inner_apply,mul_comm,eq_comm] using h

private theorem exists_covector_axis (D : SpatialPoint →L[ℝ] ℝ) :
    ∃ O : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint, ∀ i ≠ (0 : SpatialIndex), D (O (spatialDirection i)) = 0 := by
  let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm D
  have hv (z : SpatialPoint) : D z = ⟪v,z⟫ := by
    change D z = (InnerProductSpace.toDual ℝ SpatialPoint ( (InnerProductSpace.toDual ℝ SpatialPoint).symm D)) z
    rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : v = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ SpatialPoint,fun i _ => by rw [hv,h,inner_zero_left]⟩
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm h
  let O := axisAligningIsometry u
  have hO : O (spatialDirection 0) = u := axisAligningIsometry_apply _ hu
  have hvu : v = ‖v‖ • u := by simp [u,smul_smul,norm_ne_zero_iff.mpr h]
  refine ⟨O,fun i hi => ?_⟩
  rw [hv,hvu,← hO,real_inner_smul_left,O.inner_map_map]
  simp [spatialDirection,EuclideanSpace.inner_single_left,hi]


/-- Every interior point admits a genuine smooth chart centered there,
contained in the manifold interior, with orthonormal coordinate frame,
vanishing first metric derivative, and its first axis aligned with the
differential of the given scalar. The zero differential is included. -/
theorem exists_slope_aligned_normal_chart (data : SmoothInitialData M) (F : M → ℝ)
    (z : M) (hz : (𝓡∂ 3).IsInteriorPoint z)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F z) :
    ∃ chart : SmoothCoordinateChart M,
      chart.chart.source ⊆ (𝓡∂ 3).interior M ∧ (0 : SpatialPoint) ∈ chart.chart.target ∧
      chart.chart.symm 0 = z ∧ z ∈ chart.chart.source ∧ chart.chart z = 0 ∧
      chart.metricInCoordinates data 0 = 1 ∧ fderiv ℝ (chart.metricInCoordinates data) 0 = 0 ∧
      ∀ i ≠ (0 : SpatialIndex), partialDerivative i (F ∘ chart.chart.symm) 0 = 0 := by
  let c := interiorSmoothCoordinateChart z
  let x := c.chart z
  have hc : z ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hz
  have hx : x ∈ c.chart.target := c.chart.map_source hc
  have hback : c.chart.symm x = z := c.chart.left_inv hc
  obtain ⟨L,hL⟩ := exists_metric_whitener _ (c.metricInCoordinates_posDef data hx)
  obtain ⟨n,hnS,hnT,hnInv,hnG,_⟩ := exists_linear_rechart_at c data x hx L
  have hcenter : n.chart.symm 0 = z := hnInv.trans hback
  have hdf (c' : SmoothCoordinateChart M) (y : SpatialPoint) (ht : y ∈ c'.chart.target)
      (hb : c'.chart.symm y = z) : DifferentiableAt ℝ (F ∘ c'.chart.symm) y := by
    have hm := c'.inverse_smooth.mdifferentiableOn (by simp) y ht
    have hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c'.chart.symm y) := hb ▸ hF
    exact (hf.comp y (hm.mdifferentiableAt (c'.chart.open_target.mem_nhds ht))).differentiableAt
  obtain ⟨O,hO⟩ := exists_covector_axis (fderiv ℝ (F ∘ n.chart.symm) 0)
  obtain ⟨a,haS,haT,haInv,haG,haD⟩ := exists_linear_rechart_at n data 0 hnT O.toContinuousLinearEquiv
  have hunit : a.metricInCoordinates data 0 = 1 := by
    rw [haG,hnG,hL]
    exact orthogonal_metric_change O
  obtain ⟨b,hbS,hbT,hbInv,hbG,hbDG,hbD⟩ := exists_metric_normal_rechart a data 0 haT hunit
  have hbz : b.chart.symm 0 = z := hbInv.trans (haInv.trans hcenter)
  have hdir := haD F (hdf n 0 hnT hcenter)
  refine ⟨b,hbS.trans (haS.trans (hnS.trans (interiorEuclideanChart_source_subset_interior z))),
    hbT,hbz,hbz ▸ b.chart.map_target hbT,hbz ▸ b.chart.right_inv hbT,hbG,hbDG,?_⟩
  intro i hi
  unfold partialDerivative
  rw [hbD F hdir.differentiableAt,hdir.fderiv]
  exact hO i hi

end JSPPenrose.SmoothCoordinateChart
