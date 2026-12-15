import JSPPenrose.TraceBallAccess
import JSPPenrose.TraceBallMaximum
import JSPPenrose.TraceLevelSeparation

/-! One fixed ramp produces a sequence of interior contacts below any prescribed slightly larger negative threshold. -/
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

theorem ball_contacts (hΩ : IsOpen Ω) (hu : ∀ i, Continuous (u i))
    (hzero : ∀ i, ∀ p ∈ frontier Ω, u i p = 0)
    (h : c.symm y ∈ relaxedLevel u Ω k)
    (hr : 0 < r) (hc : closedBall y r ⊆ c.target)
    (hφ : ContinuousOn φ (closedBall y r)) (hz : φ y = 0)
    (hsmall : ∀ z ∈ closedBall y r, φ z ≤ 1/2)
    (hsep : ∀ z ∈ sphere y r, c.symm z ∈ relaxedLevel u Ω k → φ z < 0)
    {b : ℝ} (hkb : k < b) (hb : b < 0) :
    ∃ m, ∃ j : ℕ → ℕ, ∃ x : ℕ → SpatialPoint, Tendsto j atTop atTop ∧
      ∀ i, x i ∈ closedBall y r ∧ u (j i) (c.symm (x i)) < b ∧
        IsLocalMax (fun a => φ a - ramp k m (u (j i) (c.symm a))) (x i) := by
  obtain ⟨n,hn⟩ := level_separation (isCompact_sphere y r)
    (c.continuousOn_symm.mono (sphere_subset_closedBall.trans hc))
    (hφ.mono sphere_subset_closedBall) hsep
  obtain ⟨m,hm,hsl⟩ := ((eventually_ge_atTop n).and
    (slack_zero.eventually_lt_const (sub_pos.mpr hkb))).exists
  have hk : k + slack m < b := by linarith only [hsl]
  have hs : ∀ z ∈ sphere y r, c.symm z ∈ nearLevel u Ω k m → φ z < -slack m :=
    fun z hz hu => (hn z hz (nearLevel_anti _ _ _ hm hu)).trans_le
      (neg_le_neg (slack_anti hm))
  have ha := hφ.continuousAt (closedBall_mem_nhds y hr)
  have h' (N : ℕ) : ∃ i ≥ N, ∃ z ∈ closedBall y r, u i (c.symm z) < b ∧
      IsLocalMax (fun a => φ a - ramp k m (u i (c.symm a))) z := by
    obtain ⟨i,hi,p,hp,hpΩ,hv,hh⟩ := ball_access (hc (mem_closedBall_self hr.le))
      h hr ha hz m (max N m)
    obtain ⟨z,hz',_,hzv,hm'⟩ := ball_maximum hΩ (le_max_right N m |>.trans hi) (hu i)
      (hzero i) hc hφ hsmall hs (hk.trans hb).le hp hpΩ hv hh
    exact ⟨i,(le_max_left N m).trans hi,z,hz',hzv.trans hk,hm'⟩
  choose j hj x hx hv hm' using h'
  exact ⟨m,j,x,tendsto_atTop_mono hj tendsto_id,fun i => ⟨hx i,hv i,hm' i⟩⟩

end JSPPenrose.FixedProfileJet.Exterior
