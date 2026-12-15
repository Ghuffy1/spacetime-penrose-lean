module

public import ProfileEstimates.FirstProfileCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Bundle Elliptic CoupledWarp Matrix Filter Set Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

private theorem power_hasFDerivAt (p : ℝ) (x : SpatialPoint) (hx : x ≠ 0) :
    HasFDerivAt (fun y : SpatialPoint => ‖y‖ ^ p) ((p*‖x‖^(p-2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p/2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

private theorem power_partial (p : ℝ) (x : SpatialPoint) (hx : x ≠ 0) (i : SpatialIndex) :
    partialDerivative i (fun y : SpatialPoint => ‖y‖ ^ p) x = p*‖x‖^(p-2)*x i := by
  rw [partialDerivative,(power_hasFDerivAt p x hx).fderiv]
  simp [spatialDirection,EuclideanSpace.inner_single_right,innerSL_apply_apply]

/-- The radial power's covariant Hessian factors into its positive scalar
weight and an angular matrix involving the Hessian of r²/2. -/
theorem coordinateHessian_inverse_power (g : TensorField) (β : ℝ) (x : SpatialPoint)
    (hx : x ≠ 0) (i k : SpatialIndex) :
    coordinateHessian g (fun y : SpatialPoint => ‖y‖^(-β)) x i k =
      β*‖x‖^(-β-2)*((β+2)*(x i/‖x‖)*(x k/‖x‖)-coordinateHessian g quadraticRadius x i k) := by
  have hn := norm_pos_iff.mpr hx
  have hgerm : partialDerivative k (fun y : SpatialPoint => ‖y‖^(-β)) =ᶠ[𝓝 x]
      fun y => (-β)*‖y‖^(-β-2)*y k := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact power_partial (-β) y hy k
  have hproj : DifferentiableAt ℝ (fun y : SpatialPoint => y k) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) k).differentiableAt
  have hcoord : partialDerivative i (fun y : SpatialPoint => y k) x = (1 : CovariantTensor) i k := by
    simpa only [show (fun y : SpatialPoint => y k) = partialDerivative k quadraticRadius from
      funext fun y => (quadraticRadius_partial k y).symm] using quadraticRadius_second_partial i k x
  have heq : partialDerivative i (partialDerivative k (fun y : SpatialPoint => ‖y‖^(-β))) x =
      partialDerivative i (fun y : SpatialPoint => (-β)*‖y‖^(-β-2)*y k) x := by
    simp only [partialDerivative,hgerm.fderiv_eq]
  have hscalar := (power_hasFDerivAt (-β-2) x hx).differentiableAt
  have hpartial : partialDerivative i (fun y : SpatialPoint => (-β)*‖y‖^(-β-2)) x =
      (-β)*((-β-2)*‖x‖^(-β-2-2)*x i) := by
    rw [partialDerivative_mul (differentiableAt_const _) hscalar i,power_partial _ _ hx]
    simp [partialDerivative]
  have hshift : ‖x‖ ^(-β-2-2) * ‖x‖ ^2 = ‖x‖ ^(-β-2) := by
    calc _ = ‖x‖^((-β-2-2)+(2:ℝ)) := by rw [Real.rpow_add hn,Real.rpow_two]
         _ = _ := by congr 1; ring
  unfold coordinateHessian
  rw [heq,partialDerivative_mul (hscalar.const_mul (-β)) hproj i,hpartial,hcoord]
  simp only [power_partial _ _ hx,quadraticRadius_second_partial,quadraticRadius_partial]
  have hperm : (∑ j, coordinateChristoffel g x j i k * ((-β)*‖x‖^(-β-2)*x j)) =
      (-β)*‖x‖^(-β-2)*(∑ j, coordinateChristoffel g x j i k*x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hperm]
  field_simp [hn.ne']
  linear_combination β*(β+2)*x i*x k*hshift

private def radialMatrix (β : ℝ) (H : CovariantTensor) (e : SpatialPoint) (i k : SpatialIndex) : ℝ :=
  (β+2)*e i*e k-H i k

private def radialTrace (β : ℝ) (G H : CovariantTensor) (e : SpatialPoint) : ℝ :=
  ∑ i, ∑ k, G i k*radialMatrix β H e i k

private def radialDirection (β : ℝ) (G H : CovariantTensor) (e : SpatialPoint) : ℝ :=
  let v := G *ᵥ (fun i => e i)
  ∑ i, ∑ k, v i*v k*radialMatrix β H e i k

private theorem metric_radial_limits (β : ℝ) (e : SpatialPoint) (he : ‖e‖ = 1) :
    radialTrace β 1 1 e = β-1 ∧ radialDirection β 1 1 e = β+1 := by
  have hnorm := EuclideanSpace.real_norm_sq_eq e
  rw [he,one_pow] at hnorm
  simp only [Fin.sum_univ_three] at hnorm
  constructor
  · simp [radialTrace,radialMatrix,Fin.sum_univ_three,Matrix.one_apply]
    linear_combination -(β+2)*hnorm
  · simp [radialDirection,radialMatrix,Fin.sum_univ_three,Matrix.one_apply]
    linear_combination -(β+2)*((e 0)^2+(e 1)^2+(e 2)^2+1)*hnorm+hnorm

set_option maxHeartbeats 700000 in
private theorem uniform_radial_sign (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) :
    ∀ᶠ m : CovariantTensor × CovariantTensor in 𝓝 (1,1), ∀ e : SpatialPoint, ‖e‖ = 1 →
      radialTrace β m.1 m.2 e < 0 ∧ 0 < radialDirection β m.1 m.2 e := by
  let V : Set ((CovariantTensor × CovariantTensor) × SpatialPoint) :=
    {y | radialTrace β y.1.1 y.1.2 y.2 < 0 ∧ 0 < radialDirection β y.1.1 y.1.2 y.2}
  have htr : Continuous (fun y : (CovariantTensor × CovariantTensor) × SpatialPoint =>
      radialTrace β y.1.1 y.1.2 y.2) := by unfold radialTrace radialMatrix; fun_prop
  have hdir : Continuous (fun y : (CovariantTensor × CovariantTensor) × SpatialPoint =>
      radialDirection β y.1.1 y.1.2 y.2) := by unfold radialDirection radialMatrix Matrix.mulVec dotProduct; fun_prop
  have hop : IsOpen V := (isOpen_lt htr continuous_const).inter (isOpen_lt continuous_const hdir)
  have hprod : ({(1,1)} : Set (CovariantTensor × CovariantTensor)) ×ˢ sphere (0 : SpatialPoint) 1 ⊆ V := by
    rintro ⟨m,e⟩ ⟨hm,he⟩
    have hm' : m = (1,1) := hm
    subst m
    have h := metric_radial_limits β e (by simpa using he)
    exact ⟨h.1.trans_lt (by linarith),h.2.symm ▸ (by linarith : 0 < β+1)⟩
  obtain ⟨U,W,hu,_,hc,hw,hs⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : SpatialPoint) 1) hop hprod
  filter_upwards [hu.mem_nhds (hc (Set.mem_singleton _))] with m hm
  intro e he
  have he' : e ∈ sphere (0 : SpatialPoint) 1 := by simpa only [mem_sphere,dist_zero_right] using he
  exact hs (a := (m,e)) ⟨hm,hw he'⟩

/-- A single radius works for every profile parameter and every radially
aligned jet. The canonical rank-one correction strengthens the radial
power barrier, including in the limit of a small axial eigenvalue. -/
theorem eventually_tracePrincipal_inverse_power_negative
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (c : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : c.HasRequiredDecay data) (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ r > (0 : ℝ), ∀ x : SpatialPoint, r < ‖x‖ → ∀ (scale : ℝ) (hs : 0 < scale)
      (j : Input) (α : ℝ), (∀ i, j.2.2.1 i = α*x i) →
      let g := c.metricInCoordinates data
      (∑ i, ∑ k, tracePrincipal (g x)⁻¹ scale hs j i k *
        coordinateHessian g (fun y : SpatialPoint => ‖y‖^(-β)) x i k) < 0 := by
  let g := c.metricInCoordinates data
  let B := coordinateHessian g quadraticRadius
  have hd : Tendsto (fun x => B x - g x) (cocompact SpatialPoint) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (c.quadraticRadiusHessian_sub_metric_and_radius_tensor_tendsto_zero data hdecay).1
  have hB : Tendsto B (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [g,sub_add_cancel,zero_add] using hd.add (c.metricInCoordinates_tendsto_one data hdecay)
  have hall := ((c.inverseMetric_tendsto_one data hdecay).prodMk_nhds hB).eventually (uniform_radial_sign β hβ hβ₁)
  obtain ⟨S,hS,hout⟩ := mem_cocompact.mp hall
  obtain ⟨r,hr,hbound⟩ := hS.isBounded.exists_pos_norm_le
  refine ⟨r,hr,?_⟩
  intro x hx scale hs j α hdf
  let e : SpatialPoint := ‖x‖⁻¹ • x
  let G := (g x)⁻¹
  let v := G *ᵥ (fun i => e i)
  let m := correction G scale hs j
  have hn := hr.trans hx
  have hnx := norm_pos_iff.mp hn
  have he : ‖e‖ = 1 := by simp [e,norm_smul,hn.ne']
  have hei (i : SpatialIndex) : e i = x i/‖x‖ := by simp [e,div_eq_inv_mul]
  obtain ⟨htr,hdir⟩ := hout (show x ∉ S from fun h => hx.not_ge (hbound x h)) e he
  change radialTrace β G (B x) e < 0 at htr
  change 0 < radialDirection β G (B x) e at hdir
  have hcov : j.2.2.1 = (α*‖x‖) • (fun i : SpatialIndex => e i) := by
    ext i
    rw [hdf]; simp only [Pi.smul_apply,smul_eq_mul,hei]; field_simp [hn.ne']
  have hgrad (i : SpatialIndex) : gradient G j i = (α*‖x‖)*v i := by
    simp [gradient,hcov,Matrix.mulVec_smul,v]
  have hm : 0 ≤ m := by
    apply mul_nonneg _ (sq_nonneg _)
    exact div_nonneg (by linarith only [(profileSlope_bounds hs.le (height G scale hs j)).1]) (response_pos G scale hs j).le
  have hcoef : 0 ≤ m*(α*‖x‖)^2 := mul_nonneg hm (sq_nonneg _)
  have hsign : radialTrace β G (B x) e-m*(α*‖x‖)^2*radialDirection β G (B x) e < 0 :=
    by linarith only [htr,mul_nonneg hcoef hdir.le]
  apply lt_of_eq_of_lt _ (mul_neg_of_pos_of_neg (mul_pos hβ (Real.rpow_pos_of_pos hn (-β-2))) hsign)
  
  change (∑ i, ∑ k, tracePrincipal G scale hs j i k * _) = _
  simp only [coordinateHessian_inverse_power (c.metricInCoordinates data) β x hnx,← hei,tracePrincipal,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply,hgrad,radialTrace,radialDirection,mul_sub,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [radialMatrix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _


  dsimp only [v,m,B,g]
  ring

private theorem power_annulus_comparison (g : TensorField) (r R β C τ scale : ℝ)
    (hr : 0 < r) (hC : 0 < C) (hτ : 0 < τ) (hβ : 0 < β) (hs : 0 < scale)
    (f : SpatialPoint → ℝ) (j : SpatialPoint → Input)
    (hf : ContinuousOn f {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ R})
    (hi : ∀ x, ‖x‖ = r → |τ*f x| ≤ C*(r^(-β)-R^(-β)))
    (ho : ∀ x, ‖x‖ = R → f x = 0)
    (heq : ∀ x, r < ‖x‖ → ‖x‖ < R → ((g x)⁻¹).PosDef ∧ ContDiffAt ℝ 2 f x ∧
      (∀ i, (j x).2.2.1 i = partialDerivative i f x) ∧ (j x).2.2.2 = coordinateHessian g f x ∧
      traceValue (g x)⁻¹ 0 scale hs (j x) = τ*f x)
    (hbar : ∀ x, r < ‖x‖ → ∀ α : ℝ, (∀ i, (j x).2.2.1 i = α*x i) →
      (∑ i, ∑ k, tracePrincipal (g x)⁻¹ scale hs (j x) i k *
        coordinateHessian g (fun y : SpatialPoint => ‖y‖^(-β)) x i k) < 0) :
    ∀ x : SpatialPoint, r ≤ ‖x‖ → ‖x‖ ≤ R → |τ*f x| ≤ C*(‖x‖^(-β)-R^(-β)) := by
  let ann : Set SpatialPoint := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  let ψ := fun y : SpatialPoint => ‖y‖ ^(-β)
  have hpow (y : SpatialPoint) (hn : 0 < ‖y‖) : ContDiffAt ℝ 2 ψ y :=
    (Real.contDiffAt_rpow_const_of_ne hn.ne').comp y (contDiffAt_norm ℝ (norm_pos_iff.mp hn))
  have hcompact : IsCompact ann := by
    have he : ann = closedBall (0 : SpatialPoint) R ∩ {x | r ≤ ‖x‖} := by
      ext y; simp [ann,and_comm]
    rw [he]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hψ : ContinuousOn ψ ann := fun y hy => (hpow y (hr.trans_le hy.1)).continuousAt.continuousWithinAt
  intro x hxr hxR
  have hx : x ∈ ann := ⟨hxr,hxR⟩
  have signed (σ : ℝ) (hsign : |σ|=1) : σ*(τ*f x) ≤ C*(ψ x-R^(-β)) := by
    by_contra! hfail
    let sgn := σ*τ
    let z := fun y : SpatialPoint => sgn*f y+(-C)*ψ y
    obtain ⟨y,hy,hmax⟩ := hcompact.exists_isMaxOn ⟨x,hx⟩
      (show ContinuousOn z ann from (continuousOn_const.mul hf).add (continuousOn_const.mul hψ))
    have hxy := isMaxOn_iff.mp hmax x hx
    change sgn*f x+(-C)*ψ x ≤ sgn*f y+(-C)*ψ y at hxy
    have hsup : C*(ψ y-R^(-β)) < sgn*f y := by dsimp only [sgn] at *; linarith only [hxy,hfail,mul_assoc σ τ (f x)]
    have hre : sgn*f y ≤ |τ*f y| := by
      calc sgn*f y = σ*(τ*f y) := mul_assoc .. 
           _ ≤ |σ*(τ*f y)| := le_abs_self _
           _ = _ := by rw [abs_mul,hsign,one_mul]
    have hinner : r < ‖y‖ := lt_of_le_of_ne hy.1 (fun eq => by
      have h := hi y eq.symm
      have he : ψ y = r^(-β) := by change ‖y‖^(-β) = r^(-β); rw [eq]
      linarith only [hre,h,hsup,he ▸ hsup])
    have houter : ‖y‖ < R := lt_of_le_of_ne hy.2 (fun eq => by
      rw [ho y eq,mul_zero,show ψ y=R^(-β) from congrArg (fun t : ℝ => t^(-β)) eq] at hsup
      linarith)
    have hnb : ann ∈ 𝓝 y := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hinner,continuous_norm.continuousAt.eventually_lt_const houter]
        with z hl hu; exact ⟨hl.le,hu.le⟩
    have hlocal : IsLocalMax z y := hmax.isLocalMax hnb
    have hyn := hr.trans hinner
    have hψ₂ := hpow y hyn
    obtain ⟨hG,hf₂,hdf,hH,hsol⟩ := heq y hinner houter
    have hsgn : sgn ≠ 0 := mul_ne_zero (fun h => by simp [h] at hsign) hτ.ne'
    have hgrad := hlocal.fderiv_eq_zero
    change fderiv ℝ (fun z => sgn*f z+(-C)*ψ z) y = 0 at hgrad
    rw [fderiv_fun_add ((hf₂.differentiableAt (by norm_num)).const_mul sgn)
      ((hψ₂.differentiableAt (by norm_num)).const_mul (-C)), fderiv_const_mul (hf₂.differentiableAt (by norm_num)) sgn,
      fderiv_const_mul (hψ₂.differentiableAt (by norm_num)) (-C)] at hgrad
    have halign (i : SpatialIndex) : (j y).2.2.1 i = C*((-β)*‖y‖^(-β-2))/sgn*y i := by
      have h := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection i)) hgrad
      change sgn*partialDerivative i f y + (-C)*partialDerivative i ψ y = 0 at h
      rw [power_partial (-β) y (norm_pos_iff.mp hyn) i] at h
      rw [hdf]
      field_simp [hsgn]
      linarith only [h]
    let S := fun z => tracePrincipal (g z)⁻¹ scale hs (j z)
    let P := fun z => matrixCLM (S z)
    let d := connectionDrift g S
    let zer := fun _ : SpatialPoint => (0 : ℝ)
    have hneg := hbar y hinner _ halign
    have hpos := tracePrincipal_posDef (g y)⁻¹ hG scale hs (j y)
    have hpsd (ξ : SpatialPoint) : 0 ≤ ⟪P y ξ,ξ⟫ := by
      change 0 ≤ ⟪matrixCLM (S y) ξ,ξ⟫
      rw [real_inner_comm,matrixCLM,Matrix.inner_toEuclideanCLM]
      exact hpos.posSemidef.dotProduct_mulVec_nonneg _
    have hmaxop := le_nondivOperator_of_isLocalMax (A:=P) (b:=d) (c:=zer)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hpos.isHermitian) hpsd
      ((contDiffAt_const.mul hf₂).add (contDiffAt_const.mul hψ₂)) hlocal
    change 0* z y ≤ nondivOperator P d zer z y at hmaxop
    dsimp only [z] at hmaxop
    rw [nondivOperator_add_smul P d zer (contDiffAt_const.mul hf₂) hψ₂] at hmaxop
    have hlin := nondivOperator_add_smul P d zer (contDiffAt_const (c := (0 : ℝ))) hf₂ sgn
    simp only [zero_add,nondivOperator_const,mul_zero] at hlin
    rw [hlin,end_operator_eq_contraction g S zer f y hf₂,end_operator_eq_contraction g S zer ψ y hψ₂] at hmaxop
    change 0*_ ≤ sgn*(-(∑ i, ∑ k, S y i k*coordinateHessian g f y i k)+0*f y) +
      (-C)*(-(∑ i, ∑ k, S y i k*coordinateHessian g ψ y i k)+0*ψ y) at hmaxop
    rw [traceValue_zeroTensor_contraction,hH] at hsol
    change fluxWeight (g y)⁻¹ scale hs (j y)*(∑ i, ∑ k, S y i k*coordinateHessian g f y i k) = τ*f y at hsol
    have hb : 0 < fluxWeight (g y)⁻¹ scale hs (j y) :=
      div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (denominator_pos _ _ _ _))
    have hnon : 0 ≤ C*(ψ y - R^(-β)) := mul_nonneg hC.le (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos hyn houter.le (neg_nonpos.mpr hβ.le)))
    have hcontr : 0 < sgn*(∑ i, ∑ k, S y i k*coordinateHessian g f y i k) := by
      apply pos_of_mul_pos_right (a:=fluxWeight (g y)⁻¹ scale hs (j y)) _ hb.le
      nlinarith only [mul_pos hτ (hnon.trans_lt hsup),congrArg (sgn * ·) hsol]
    change (∑ i, ∑ k, S y i k*coordinateHessian g ψ y i k) < 0 at hneg
    linarith only [hmaxop,hcontr,mul_neg_of_pos_of_neg hC hneg]
  exact abs_le.mpr ⟨by linarith only [signed (-1) (by norm_num)],by simpa only [one_mul] using signed 1 (by norm_num)⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Weighted end decay of the capillary forcing on the canonical Dirichlet
truncations. The inner radius and constant precede the solution, outer
radius, lapse scale, capillarity and tensor multiplier. -/
theorem classical_truncation_capillary_power_decay (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) (hcore : e.compactSet.Nonempty) (S : Set M) (hS : IsCompact S)
    (hK : ∀ p ∉ S, data.secondFundamentalForm p = 0) (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ R : ℝ, 2*r ≤ R → let D := (e.outerTail R)ᶜ
      ∀ (scale τ a : ℝ) (hs : 0 < scale), 0 < τ → ∀ (F Z : M → ℝ), ContinuousOn F D →
      (∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0) →
      SolvesFirstTrace D data F Z a scale τ hs → ∀ x : SpatialPoint, r ≤ ‖x‖ → ‖x‖ ≤ R →
       |τ*F (e.chart.symm x)| ≤ |a| * C*(‖x‖^(-β)-R^(-β)) := by
  let T := data.intrinsicTrace data.secondFundamentalForm
  have hcontinuous : Continuous T := continuous_iff_continuousAt.mpr fun _ =>
    (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).continuousAt
  have hsupport : HasCompactSupport T := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro p hp
    by_contra hout
    apply hp
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [show T p = _ from data.intrinsicTrace_eq_sum data.secondFundamentalForm p
      (stdOrthonormalBasis ℝ (SpatialTangent p)),hK p hout]
    simp
  obtain ⟨B,hB⟩ := hcontinuous.norm.bddAbove_range_of_hasCompactSupport hsupport.norm
  have hT (p : M) : |T p| ≤ max B 0 := (hB ⟨p,rfl⟩).trans (le_max_left _ _)
  obtain ⟨b,hb,hbar⟩ := eventually_tracePrincipal_inverse_power_negative e data hdecay β hβ hβ₁
  obtain ⟨rS,hrS,haway⟩ := e.exists_radius_avoiding_compact data hdecay hS
  let r := max b (max e.radius rS) + 1
  have hbr : b < r := by dsimp only [r]; linarith only [le_max_left b (max e.radius rS)]
  have hsr : rS < r := by dsimp only [r]; linarith only [le_max_right b (max e.radius rS),le_max_right e.radius rS]
  have her : e.radius < r := by dsimp only [r]; linarith only [le_max_right b (max e.radius rS),le_max_left e.radius rS]
  have hr := hb.trans hbr
  let gap := r^(-β)-(2*r)^(-β)
  have hgap : 0 < gap := sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr (by linarith : r < 2*r) (neg_lt_zero.mpr hβ))
  let C := (max B 0+1)/gap
  have hC : 0 < C := div_pos (by linarith only [le_max_right B 0]) hgap
  refine ⟨r,hr,C,hC,?_⟩
  intro R hR D scale τ a hs hτ F Z hcont hDir heq x hx hxR
  have hlarge : e.radius ≤ R := by linarith only [her,hr,hR]
  have hRp : 0 < R := by linarith only [hr,hR]
  let f := F ∘ e.chart.symm
  let j := chartFirstJet e.toSmoothCoordinateChart data F Z
  have ht (y : SpatialPoint) (hy : r ≤ ‖y‖) : y ∈ e.chart.target := by
    rw [e.chart_target]; exact her.trans_le hy
  have hdom (y : SpatialPoint) (hy : r ≤ ‖y‖) (hyR : ‖y‖ ≤ R) : e.chart.symm y ∈ D := by
    apply (e.mem_compl_outerTail_iff_norm_le hlarge (e.chart.map_target (ht y hy))).2
    simpa only [e.chart.right_inv (ht y hy)] using hyR
  have hD := e.isCompact_compl_outerTail data hdecay hcore hlarge
  by_cases haz : a = 0
  · subst a
    have hzero := classical_first_profile_eq_zero D data F Z scale τ hs hτ hD hcont hDir heq (hdom x hx hxR)
    change F (e.chart.symm x) = 0 at hzero
    simp [hzero]
  have hcont' : ContinuousOn f {y | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
    hcont.comp (e.chart.continuousOn_symm.mono (fun y hy => ht y hy.1)) fun y hy => hdom y hy.1 hy.2
  apply power_annulus_comparison (e.metricInCoordinates data) r R β (|a| * C) τ scale hr
    (mul_pos (abs_pos.mpr haz) hC) hτ hβ hs f j hcont' _ _ _ _ x hx hxR
  · intro y hy
    have hyR : ‖y‖ ≤ R := by linarith only [hy,hR,hr]
    have hbound := classical_capillary_bound D data F Z a scale τ (max B 0) hs hτ (le_max_right _ _)
      (fun p _ => hT p) hD hcont hDir heq _ (hdom y hy.ge hyR)
    have hg' : gap ≤ r^(-β)-R^(-β) := by
      have hp := Real.rpow_le_rpow_of_nonpos (by linarith only [hr] : 0 < 2*r) hR (neg_nonpos.mpr hβ.le)
      dsimp only [gap]; linarith only [hp]
    have hid : C*gap = max B 0+1 := div_mul_cancel₀ _ hgap.ne'
    calc |τ*f y| ≤ |a| * max B 0 := hbound
         _ ≤ |a| * (C*gap) := mul_le_mul_of_nonneg_left (by rw [hid]; linarith) (abs_nonneg a)
         _ = (|a| * C)*gap := (mul_assoc ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hg' (mul_nonneg (abs_nonneg _) hC.le)
  · intro y hy
    have hlow : r ≤ ‖y‖ := by linarith only [hy,hr,hR]
    apply hDir _ (hdom y hlow hy.le)
    intro hreg
    have hlt := (ArtificialSphereCoordinates.mem_truncation_iff_norm_lt e hRp hlarge (e.chart.map_target (ht y hlow))).1 hreg.1
    rw [e.chart.right_inv (ht y hlow),hy] at hlt
    exact (lt_irrefl R) hlt
  · intro y hy hyR
    have htar := ht y hy.le
    have hsrc := e.chart.map_target htar
    have hinside := (ArtificialSphereCoordinates.mem_truncation_iff_norm_lt e hRp hlarge hsrc).2
      (by simpa only [e.chart.right_inv htar] using hyR)
    obtain ⟨hf,htq⟩ := heq e.toSmoothCoordinateChart y htar ⟨hinside,e.source_subset_interior hsrc⟩
    have hzero : e.tensorInCoordinates data y = 0 := by
      ext i k
      change data.secondFundamentalForm (e.chart.symm y) _ _ = 0
      rw [hK _ (haway _ (hsr.trans hy))]; rfl
    change traceValue _ (a • e.tensorInCoordinates data y) _ _ _ = _ at htq
    rw [hzero,smul_zero] at htq
    exact ⟨(e.metricInCoordinates_posDef data htar).inv,hf,fun _ => rfl,rfl,htq⟩
  · intro y hy α halign
    exact hbar y (hbr.trans hy) scale hs (j y) α halign

end JSPPenrose.FixedProfileJet
