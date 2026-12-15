import JSPPenrose.FrozenSecantEnergy

/-! Uniform Morrey growth for weak gradient energy when the flux residual is small compared with the gradient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

def FrozenEnergySolution (A : SpatialPoint →L[ℝ] SpatialPoint) (δ F : ℝ)
    (D : Set SpatialPoint) (U : SpatialPoint → SpatialPoint) : Prop :=
  ∃ graph : H1amb D, graph ∈ W12 D ∧
    vectorOfClasses (fun i => graph i.succ) =ᵐ[volume.restrict D] U ∧
    ∃ flux forcing : Lp SpatialPoint 2 (volume.restrict D),
      (∀ᵐ x ∂volume.restrict D, ‖forcing x‖ ≤ F) ∧
      (∀ᵐ x ∂volume.restrict D, ‖flux x + forcing x - A (U x)‖ ≤ δ * ‖U x‖) ∧
      ∀ test : H01 D, inner ℝ flux (vectorOfClasses (fun i => (test : H1amb D) i.succ)) = 0

theorem frozen_energy_morrey (ell mb : ℝ) (hl : 0 < ell) (hm : 0 ≤ mb) :
    ∃ δ > (0:ℝ), ∀ R B F : ℝ, 0 < R → R ≤ 1 → 0 ≤ B → 0 ≤ F →
    ∃ L > (0:ℝ), ∀ (matrix : CovariantTensor),
      (∀ i j, |matrix i j| ≤ mb) →
      (∀ v : SpatialPoint, ell * ‖v‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix v) v) →
      ‖Elliptic.matrixCLM matrix‖ ≤ mb →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      ∀ (p : SpatialPoint) (U : SpatialPoint → SpatialPoint),
      (∫ x in ball p R, ‖U x‖^2) ≤ B →
      (∀ r ∈ Ioc (0:ℝ) R, FrozenEnergySolution (Elliptic.matrixCLM matrix) δ F (ball p r) U) →
      ∀ r ∈ Ioc (0:ℝ) R, (∫ x in ball p r, ‖U x‖^2) ≤ L * r^(5/2:ℝ) := by
  obtain ⟨C,hC,step⟩ := exists_weak_gradient_energy_step ell mb hl hm
  obtain ⟨s,⟨hs,hs1⟩,hs',δ,hd,H,hH,absorb⟩ := energy_scale C ell hC hl
  refine ⟨δ,hd,?_⟩
  intro R B F hr hr1 hb hf
  let D := H * F^2 * (Real.pi * 4 / 3)
  obtain ⟨L,hL,iterate⟩ := energy_growth_from_steps hr hr1 hs hs1 hb
    (show 0 ≤ D by dsimp only [D]; positivity)
  refine ⟨L,hL,?_⟩
  intro matrix entries coer op symm p U base balls
  let E := fun r : ℝ => ∫ x in ball p r, ‖U x‖^2
  apply iterate E base
  · intro a _ b zb hab
    obtain ⟨g,_,heq,_⟩ := balls b zb
    have mem := (Lp.memLp (vectorOfClasses (fun i => g i.succ))).ae_eq heq
    exact setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem)
      (ae_of_all _ (fun x => sq_nonneg _)) (Eventually.of_forall (ball_subset_ball hab))
  intro r zr
  obtain ⟨g,hg,heq,j,f,bdf,hres,weak⟩ := balls r zr
  obtain ⟨A,hA,ha⟩ := frozen_secant (Elliptic.matrixCLM matrix) hd.le
    (volume.restrict (ball p r)) U (fun x => j x + f x) hres
  have flux : j =ᵐ[volume.restrict (ball p r)] fun x =>
      A x (vectorOfClasses (fun i => g i.succ) x) - f x := by
    filter_upwards [heq,ha] with x eq h
    rw [eq,h,add_sub_cancel_right]
  have hstep := step matrix entries coer op symm p zr.1 g hg A j f flux weak δ F hd.le hf hA 0
    (by simpa only [sub_zero] using bdf) (show 0 < 2048*s by positivity) hs'
  have eq (a : ℝ) (sub : a ≤ r) :
      (∫ x in ball p a, ‖vectorOfClasses (fun i => g i.succ) x‖ ^ 2) = E a := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball sub) heq] with x hx
    rw [hx]
  have small : r*s ≤ r := mul_le_of_le_one_right zr.1.le hs1.le
  rw [show r * (2048*s) / 2048 = r*s by ring,deviation_zero_integral,
    deviation_zero_integral,norm_graph_energy,eq _ small,eq _ le_rfl] at hstep
  refine hstep.trans ((absorb (E r) _ (integral_nonneg fun _ => sq_nonneg _)).trans_eq ?_)
  rw [volume_energy_ball p zr.1]
  dsimp only [D]
  ring

end JSPPenrose.CompactFlatHessian
