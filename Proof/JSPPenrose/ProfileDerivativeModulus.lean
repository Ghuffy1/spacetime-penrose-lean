import JSPPenrose.ProfileSlopeFamily

/-! Continuity in location, prescribed value and slope on the compact set of allowed data gives a common modulus for the slope derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open JSPPenrose.CoupledWarp
theorem profile_derivative_modulus (p : SpatialPoint) (R V K P : ℝ)
    (hk : 0 ≤ K) (scale : ℝ) (h : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (density : SpatialPoint → ℝ)
    (T : ℝ) (hf : Continuous frame) (hd : Continuous density)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ z : SpatialPoint → ℝ,
      (∀ x ∈ closedBall p R, |z x| ≤ V) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, |z x - z y| ≤ K * ‖x-y‖) →
      ∀ c ∈ closedBall p R, ∀ x ∈ closedBall p R, dist x c < ρ →
      ∀ w : SpatialPoint, ‖w‖ ≤ P → ∀ v ∈ ball w ρ,
        ‖fderiv ℝ (metricProfileEllipticExtension scale h frame density z T x) v -
          fderiv ℝ (metricProfileEllipticExtension scale h frame density z T c) w‖ ≤ δ := by
  let A := fun a : SpatialPoint × ℝ × SpatialPoint =>
    fderiv ℝ (profileSlopeFamily scale h frame density T a.1 a.2.1) a.2.2
  have cont : Continuous A := profileSlopeFamily_continuous_derivative scale h frame density T hf hd
  let D := closedBall p R ×ˢ Icc (-V) V ×ˢ closedBall (0 : SpatialPoint) (P+1)
  have compact : IsCompact D :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨η,hη,modulus⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) δ hδ
  let ρ := min 1 (min η (η/(K+1)))
  have hp : 0 < ρ := by dsimp only [ρ]; positivity
  refine ⟨ρ,hp,?_⟩
  intro z zv zk c hc x hx d w hw v hv
  have h1 : ρ ≤ 1 := min_le_left _ _
  have he : ρ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hk' : (K+1)*ρ ≤ η :=
    (le_div_iff₀' (by positivity : 0 < K+1)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have dv := mem_ball.mp hv
  have v' : ‖v‖ ≤ P+1 := by
    rw [dist_eq_norm] at dv
    linarith only [dv,h1,hw,norm_le_norm_sub_add v w]
  have dz : dist (z x) (z c) < η := by
    rw [Real.dist_eq]
    refine (zk x hx c hc).trans_lt ?_
    rw [← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left d.le hk).trans_lt (by linarith only [hp,hk'])
  have ma : (x,z x,v) ∈ D := ⟨hx,abs_le.mp (zv x hx),mem_closedBall_zero_iff.mpr v'⟩
  have mb : (c,z c,w) ∈ D :=
    ⟨hc,abs_le.mp (zv c hc),mem_closedBall_zero_iff.mpr (by linarith only [hw])⟩
  have dist' : dist (x,z x,v) (c,z c,w) < η := by
    simp only [Prod.dist_eq,max_lt_iff]
    exact ⟨d.trans_le he,dz,dv.trans_le he⟩
  have b := (modulus _ ma _ mb dist').le
  rw [dist_eq_norm] at b
  exact b

end JSPPenrose.CompactFlatHessian
