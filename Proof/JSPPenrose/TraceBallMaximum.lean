import JSPPenrose.TraceRamp

/-! The contact maximum stays in the prescribed open side and in the interior of the coordinate ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {k : ℝ}
  {Ω : Set X} {x : X}
variable {c : OpenPartialHomeomorph X SpatialPoint} {φ : SpatialPoint → ℝ}
  {y : SpatialPoint} {r : ℝ} {m : ℕ}

theorem ball_maximum (hΩ : IsOpen Ω) {i : ℕ} (hi : m ≤ i)
    (hu : Continuous (u i)) (hzero : ∀ p ∈ frontier Ω, u i p = 0)
    (hc : closedBall y r ⊆ c.target)
    (hφ : ContinuousOn φ (closedBall y r))
    (hsmall : ∀ z ∈ closedBall y r, φ z ≤ 1/2)
    (hsep : ∀ z ∈ sphere y r, c.symm z ∈ nearLevel u Ω k m → φ z < -slack m)
    (hk : k + slack m ≤ 0)
    {p : SpatialPoint} (hp : p ∈ ball y r) (hpΩ : c.symm p ∈ Ω)
    (hvalue : u i (c.symm p) ≤ k + slack m/2)
    (hh : -(min (1/2) (slack m)) < φ p) :
    ∃ z ∈ closedBall y r, c.symm z ∈ Ω ∧ u i (c.symm z) < k + slack m ∧
      IsLocalMax (fun a => φ a - ramp k m (u i (c.symm a))) z := by
  let S := closedBall y r ∩ c.symm ⁻¹' closure Ω
  let f := fun a => φ a - ramp k m (u i (c.symm a))
  have hr := c.continuousOn_symm.mono hc
  have hK : IsCompact S := (isCompact_closedBall y r).of_isClosed_subset
    (hr.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closure) inter_subset_left
  have hf : ContinuousOn f S := (hφ.sub ((ramp_smooth k m).continuous.comp_continuousOn
    (hu.comp_continuousOn hr))).mono inter_subset_left
  have hpS : p ∈ S := ⟨ball_subset_closedBall hp,subset_closure hpΩ⟩
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨p,hpS⟩ hf
  have hmax' : f p ≤ f z := hmax hpS
  unfold f at hmax'
  rw [ramp_zero hvalue,sub_zero] at hmax'
  have h₁ := hsmall z hz.1
  have h₂ : φ z - ramp k m (u i (c.symm z)) > -min (1/2) (slack m) := hh.trans_le hmax'
  have hval : u i (c.symm z) < k + slack m := lt_of_ramp
    (by linarith only [h₁,h₂,min_le_left ((1:ℝ)/2) (slack m)])
  have hin : c.symm z ∈ Ω := by
    by_contra hout
    have hb : c.symm z ∈ frontier Ω := ⟨hz.2,fun h => hout (interior_subset h)⟩
    exact (hval.trans_le hk).ne (hzero _ hb)
  have hz' : z ∈ ball y r := by
    by_contra hout
    have he : z ∈ sphere y r := mem_sphere.mpr
      ((mem_closedBall.mp hz.1).antisymm (not_lt.mp (mt mem_ball.mpr hout)))
    have h₃ := hsep z he (subset_closure ⟨hin,i,hi,hval.le⟩)
    linarith only [h₂,h₃,min_le_right ((1:ℝ)/2) (slack m),ramp_nonneg k m (u i (c.symm z))]
  refine ⟨z,hz.1,hin,hval,hmax.isLocalMax (inter_mem ?_ ?_)⟩
  · exact mem_of_superset (isOpen_ball.mem_nhds hz') ball_subset_closedBall
  · exact (c.continuousAt_symm (hc hz.1)).preimage_mem_nhds
      (mem_of_superset (hΩ.mem_nhds hin) subset_closure)

end JSPPenrose.FixedProfileJet.Exterior
