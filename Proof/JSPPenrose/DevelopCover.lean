import JSPPenrose.DevelopLimits
import JSPPenrose.DevelopJet

/-! A uniform inverse neighborhood from a nonsingular joint derivative limit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
open scoped Instances
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E] [Nontrivial E] {I : Type*} {l : Filter I}
    {f : I → E → E} {u : I → E} {p y : E} {s : Set E}

theorem eventual_cover {A : Lin E} (hi : A.IsInvertible) (hs : s ∈ 𝓝 y)
    (hp : Tendsto (fun i => f i y) l (𝓝 p)) (hu : Tendsto u l (𝓝 p))
    (hd : ∀ᶠ z in l ×ˢ 𝓝 y, DifferentiableAt ℝ (f z.1) z.2)
    (hc : Tendsto (fun z => fderiv ℝ (f z.1) z.2) (l ×ˢ 𝓝 y) (𝓝 A)) :
    ∃ r : ℝ, 0 < r ∧ closedBall y r ⊆ s ∧ ∀ᶠ i in l, u i ∈ f i '' closedBall y r := by
  obtain ⟨L,rfl⟩ := hi
  let b := (L.toNonlinearRightInverse.nnNorm : ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr L.symm.norm_pos
  let a : ℝ≥0 := ⟨b/2,(half_pos hb).le⟩
  have ha : 0 < (a : ℝ) := half_pos hb
  have hv : 0 < b - (a : ℝ) := sub_pos.mpr (half_lt_self hb)
  have hk : ∀ᶠ z in l ×ˢ 𝓝 y, ‖fderiv ℝ (f z.1) z.2 - (L : Lin E)‖ ≤ (a : ℝ) :=
    (Metric.tendsto_nhds.mp hc a ha).mono fun z h => by rw [← dist_eq_norm]; exact h.le
  obtain ⟨t,ht,v,hv',he⟩ := mem_prod_iff.mp (hd.and hk)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hs hv')
  refine ⟨r,hr,hr'.trans inter_subset_left,?_⟩
  have hh := hu.dist hp
  rw [dist_self] at hh
  filter_upwards [ht,hh.eventually_le_const (mul_pos hv hr)] with i hi hui
  have hdf : ∀ x ∈ closedBall y r, DifferentiableAt ℝ (f i) x ∧
      ‖fderiv ℝ (f i) x - (L : Lin E)‖ ≤ (a : ℝ) :=
    fun x hx => he (show (i,x) ∈ t ×ˢ v from ⟨hi,(hr' hx).2⟩)
  have hm : ApproximatesLinearOn (f i) (L : Lin E) (closedBall y r) a := by
    intro x hx z hz
    exact (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw => (hdf w hw).1) (fun w hw => (hdf w hw).2) hz hx
  exact hm.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse
    hr.le (Subset.refl _) (show u i ∈ closedBall (f i y) ((b-a)*r) from mem_closedBall.mpr hui)

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
