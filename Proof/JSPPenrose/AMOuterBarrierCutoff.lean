import JSPPenrose.AMOuterGradInterior

/-! Compact chart tests with no critical zeros in their closed positive domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

open Metric
variable {T U : Set M}

structure Test (D : SmoothInitialData M) (T : Set M) (χ : M → ℝ) : Prop where
  compact : IsCompact T
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ
  upper : ∀ p ∈ T, χ p ≤ 1
  inside : ∀ p ∈ T, 0 < χ p → p ∈ interior T
  nondegenerate : ∀ p ∈ T, χ p = 0 → mvfderiv (I := 𝓡∂ 3) χ p ≠ 0

theorem Test.lower (h : Test D T χ) :
    ∃ R > (0:ℝ), ∀ p ∈ T, R ^ 2 ≤ χ p ^ 4 + 2 * D.gradientEnergy χ p := by
  rcases T.eq_empty_or_nonempty with ht|ht
  · exact ⟨1,one_pos,by simp [ht]⟩
  have hc : Continuous (fun p => χ p ^ 4 + 2 * D.gradientEnergy χ p) :=
    (h.smooth.continuous.pow 4).add (continuous_const.mul (D.gradientEnergy_smooth χ h.smooth).continuous)
  obtain ⟨p,hp,hmin⟩ := h.compact.exists_isMinOn ht hc.continuousOn
  have hk : 0 < χ p ^ 4 + 2 * D.gradientEnergy χ p := by
    rw [energy_value]
    by_cases hz : χ p = 0
    · have hh := D.gradient_norm_pos (h.nondegenerate p hp hz)
      positivity
    · have h4 := pow_pos (abs_pos.mpr hz) 4
      rw [Even.pow_abs (by decide : Even 4)] at h4
      positivity
  refine ⟨_,Real.sqrt_pos.mpr hk,?_⟩
  intro y hy
  rw [Real.sq_sqrt hk.le]
  exact hmin hy

private theorem euclidean_nondegenerate {a z : SpatialPoint} {R : ℝ} (hR : 0 < R)
    (he : R ^ 2 - ‖z - a‖ ^ 2 = 0) :
    fderiv ℝ (fun y : SpatialPoint => R ^ 2 - ‖y - a‖ ^ 2) z ≠ 0 := by
  intro hz
  have hd := (((hasFDerivAt_id z).sub_const a).norm_sq).const_sub (R ^ 2)
  have h := congrArg (fun A : SpatialPoint →L[ℝ] ℝ => A (z-a)) (hz.symm.trans hd.fderiv)
  simp only [_root_.zero_apply,_root_.neg_apply,ContinuousLinearMap.comp_apply,_root_.add_apply,id_eq,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, two_smul] at h
  nlinarith only [he,h,hR]

variable [T2Space M] [SigmaCompactSpace M]

theorem chart_test (D : SmoothInitialData M) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hU : IsOpen U) (hpu : p ∈ U) :
    ∃ T ⊆ U, ∃ χ : M → ℝ, Test D T χ ∧ p ∈ T ∧ 0 < χ p := by
  let c := interiorSmoothCoordinateChart p
  let x := c.chart p
  have ht : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hp
  have hx : x ∈ c.chart.target := c.chart.map_source ht
  have hu : c.chart.symm x ∈ U := by rw [show c.chart.symm x = p from c.chart.left_inv ht]; exact hpu
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.chart.open_target.mem_nhds hx)
      ((c.chart.continuousAt_symm hx).preimage_mem_nhds (hU.mem_nhds hu)))
  let R := min 1 r
  have hR := lt_min one_pos hr
  have hball : closedBall x R ⊆ c.chart.target ∩ c.chart.symm ⁻¹' U :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans hr'
  let T := c.chart.symm '' closedBall x R
  have hsub : T ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact (hball hz).2
  have hsource : T ⊆ c.chart.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.chart.map_target (hball hz).1
  have hc : IsCompact T := (isCompact_closedBall x R).image_of_continuousOn
    (c.chart.continuousOn_symm.mono (hball.trans inter_subset_left))
  let f : SpatialPoint → ℝ := fun z => R ^ 2 - ‖z - x‖ ^ 2
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  obtain ⟨χ,hχ,_,V,hV,hTV,_,he⟩ := exists_compact_smooth_scalar_localization T
    c.chart.source hc c.chart.open_source hsource (f ∘ c.chart)
    (hf.contMDiff.comp_contMDiffOn c.chart_smooth)
  have hfx {z : SpatialPoint} (hz : z ∈ closedBall x R) :
      (χ ∘ c.chart.symm) =ᶠ[𝓝 z] f := by
    have hz' := (hball hz).1
    have hV' : c.chart.symm z ∈ V := hTV ⟨z,hz,rfl⟩
    filter_upwards [c.chart.open_target.mem_nhds hz',
      (c.chart.continuousAt_symm hz').preimage_mem_nhds (hV.mem_nhds hV')] with y hy hy'
    rw [Function.comp_apply, he hy', Function.comp_apply,c.chart.right_inv hy]
  have hfx' {z : SpatialPoint} (hz : z ∈ closedBall x R) :
      χ (c.chart.symm z) = R ^ 2 - ‖z - x‖ ^ 2 := (hfx hz).self_of_nhds
  have hpc : p ∈ T := ⟨x,mem_closedBall_self hR.le,c.chart.left_inv ht⟩
  refine ⟨T,hsub,χ,⟨hc,hχ,?_,?_,?_⟩,hpc,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [hfx' hz]
    have hl : R ≤ 1 := min_le_left _ _
    nlinarith only [hl,show 0 < R from hR,sq_nonneg ‖z-x‖]
  · rintro _ ⟨z,hz,rfl⟩ hh
    rw [hfx' hz] at hh
    have hzb : z ∈ ball x R := by
      rw [mem_ball,dist_eq_norm]
      nlinarith only [hh,show 0 < R from hR,norm_nonneg (z-x)]
    have hop : IsOpen (c.chart.symm '' ball x R) :=
      c.chart.symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans (hball.trans inter_subset_left))
    exact interior_maximal (image_mono ball_subset_closedBall) hop ⟨z,hzb,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩ he' hn
    rw [hfx' hz] at he'
    have hi := (c.inverse_smooth.contMDiffAt
      (c.chart.open_target.mem_nhds (hball hz).1)).mdifferentiableAt (by simp)
    apply euclidean_nondegenerate hR he'
    change fderiv ℝ f z = 0
    rw [← (hfx hz).fderiv_eq (𝕜:=ℝ)]
    have hd := mvfderiv_comp z ((hχ _).mdifferentiableAt (by simp)) hi
    rw [mvfderiv_eq_fderiv,hn,ContinuousLinearMap.zero_comp] at hd
    ext v
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,_root_.zero_apply] using congrArg
      (fun A => A ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v)) hd
  · rw [he (hTV hpc)]
    simp only [Function.comp_apply,f,x,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sub_zero]
    exact sq_pos_of_pos hR

end JSPPenrose.AMOuter.Gradient
