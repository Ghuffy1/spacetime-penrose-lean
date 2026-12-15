import JSPPenrose.ShiftFluxEstimate

/-! Translation-independent energy control by a cutoff on a fixed chart ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise


variable {p : SpatialPoint} {R ell mb sp S P : ℝ}
    {u : SpatialPoint → ℝ} {J : SpatialPoint → SpatialPoint → SpatialPoint}

theorem shift_mem_ball {x c : SpatialPoint} {a t r : ℝ} (hx : x ∈ ball c a) (i : SpatialIndex)
    (sm : a + |t| ≤ r) : x + hshift i t ∈ ball c r := by
  have hn : dist (x + hshift i t) x = |t| := by
    simp only [dist_eq_norm,add_sub_cancel_left,hshift,norm_smul,Real.norm_eq_abs,
      EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
  rw [mem_ball]
  refine (dist_triangle _ x _).trans_lt ?_
  rw [hn]
  linarith only [mem_ball.mp hx,sm]

theorem shift_integral_mono {D C : Set SpatialPoint} {g : H1amb D} {U : SpatialPoint → SpatialPoint}
    (sub : C ⊆ D) (heq : vectorOfClasses (fun j => g j.succ) =ᵐ[volume.restrict D] U) :
    (∫ x in C, ‖U x‖^2) ≤ ∫ x in D, ‖U x‖^2 := by
  have m := (Lp.memLp (vectorOfClasses (fun j => g j.succ))).ae_eq heq
  exact setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m)
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall sub)

theorem ChartFluxEquation.shift_energy_base (hr : 0 < R) (hl : 0 < ell) (hm : ell ≤ mb)
    (hs : 0 ≤ sp) (hf : 0 ≤ S) (hg : 0 ≤ P) :
    ∃ B ≥ (0:ℝ), ∀ u J, ChartFluxEquation p R ell mb sp S P u J →
    ∀ (i : SpatialIndex) (t : ℝ), t ≠ 0 → |t| ≤ R/4 →
    ∀ D ⊆ closedBall p (R/3), (∫ x in D, ‖shiftSlope u i t x‖^2) ≤ B := by
  have mb0 := hl.le.trans hm
  obtain ⟨B,hB,energy⟩ := exists_uniform_weak_gradient_energy
    (show IsOpen (ball p (R/2)) from isOpen_ball) (isCompact_closedBall p (R/3))
    (closedBall_subset_ball (by linarith)) ell (3*mb) P (sp*P + S)
    hl (by positivity) hg (by positivity)
  refine ⟨B,hB,?_⟩
  intro u J E i t ht hsmall D hD
  let : IsFiniteMeasure (volume.restrict (ball p (R/2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨X⟩ := E.shift hl hm hs hf hg (ball p (R/2)) isOpen_ball
    (ball_subset_ball (by linarith)) i t ht (fun _ hx => shift_mem_ball hx i (by linarith))
  have b := energy X.graph X.sobolev X.A X.flux X.forcing X.coer X.bound X.realizes
    X.equation X.value X.load
  have sub : closedBall p (R/3) ⊆ ball p (R/2) := closedBall_subset_ball (by linarith)
  have eq := ae_restrict_of_ae_restrict_of_subset sub X.gradient_eq
  have m := (Lp.memLp (vectorOfClasses (fun j => X.graph j.succ))).mono_measure
    (Measure.restrict_mono sub le_rfl)
  have h := m.ae_eq eq
  refine (setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h)
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hD)).trans ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_)) b
  filter_upwards [eq] with x hx
  rw [hx]

theorem ShiftFluxEstimate.frozen {D : Set SpatialPoint} {F : ℝ} {i : SpatialIndex} {t : ℝ}
    (X : ShiftFluxEstimate D ell mb F P u J i t) (hd : MeasurableSet D)
    (A : SpatialPoint →L[ℝ] SpatialPoint) (δ : ℝ)
    (res : ∀ x ∈ D, ‖J (x + hshift i t) (gradient u (x + hshift i t)) -
        J (x + hshift i t) (gradient u x) - A (gradient u (x + hshift i t) - gradient u x)‖ ≤
          δ * ‖gradient u (x + hshift i t) - gradient u x‖) :
    FrozenEnergySolution A δ F D (shiftSlope u i t) := by
  refine ⟨X.graph,X.sobolev,X.gradient_eq,X.flux,X.forcing,X.load,?_,X.equation⟩
  filter_upwards [X.secant,ae_restrict_mem hd] with x eq hx
  rw [eq,shiftSlope,map_smul,← smul_sub,norm_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left (res x hx) (norm_nonneg _)).trans_eq (mul_left_comm _ _ _)

end JSPPenrose.CompactFlatHessian
