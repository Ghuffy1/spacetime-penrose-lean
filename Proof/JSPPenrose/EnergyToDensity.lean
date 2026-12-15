import JSPPenrose.HessianDensityComparison

/-! A local nonnegative energy with exponent 5/2 bounds the total variation of a truncated signed source on every closed ball, for arbitrary centers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

def growthConstant (W L : ℝ) := W * (Real.pi * 4 / 3 + L) * 2^(5/2:ℝ)

theorem energy_to_density {p : SpatialPoint} {a L W : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hw : 0 ≤ W) {U : Set SpatialPoint} (hu : IsOpen U)
    {g Q : SpatialPoint → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ Q x)
    (mass : ∀ c ∈ ball p a, ∀ r ∈ Ioc (0:ℝ) a,
      IntegrableOn Q (ball c r ∩ U) volume ∧ (∫ x in ball c r ∩ U, Q x) ≤ L * r^(5/2:ℝ))
    (small : ∀ x ∈ ball p (a/4) ∩ U, |g x| ≤ W * (1 + Q x))
    (off : ∀ x ∉ ball p (a/4) ∩ U, g x = 0) :
    Integrable g volume ∧
      ∀ c : SpatialPoint, ∀ r : ℝ, 0 < r → r ≤ a/4 →
        (volume.withDensity (fun x => ENNReal.ofReal |g x|)) (closedBall c r) ≤
          ENNReal.ofReal (growthConstant W L * r^(1+(3/2:ℝ))) := by
  have off' (x : SpatialPoint) (h : g x ≠ 0) : x ∈ ball p (a/4) ∩ U :=
    by_contra fun hx => h (off x hx)
  have majorizes (x : SpatialPoint) : |g x| ≤ W * (1 + Q x) := by
    by_cases h : g x = 0
    · rw [h,abs_zero]
      exact mul_nonneg hw (add_nonneg zero_le_one (hn _))
    exact small x (off' x h)
  have op (c : SpatialPoint) (r : ℝ) : MeasurableSet (ball c r ∩ U) :=
    (isOpen_ball.inter hu).measurableSet
  obtain ⟨hi,hm⟩ := mass p (mem_ball_self ha) a ⟨ha,le_rfl⟩
  have all : Integrable g volume := by
    have src := density_on_ball MeasurableSet.univ (op p a) inter_subset_left ha ha1 hw hg hi hn hm
      (fun x _ _ => majorizes x)
      (fun x _ h => off x fun hit => h ⟨ball_subset_ball (by linarith) hit.1,hit.2⟩)
    exact integrableOn_univ.mp src.1
  refine ⟨all,?_⟩
  intro c r hr hr'
  rw [withDensity_apply _ isClosed_closedBall.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal all.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)]
  by_cases inside : c ∈ ball p a
  · have r' : 2*r ≤ a := by linarith
    obtain ⟨m,b⟩ := mass c inside (2*r) ⟨by positivity,r'⟩
    have est := (density_on_ball isClosed_closedBall.measurableSet (op c (2*r)) inter_subset_left
      (by positivity) (r'.trans ha1) hw hg m hn b (fun x _ _ => majorizes x) (C := closedBall c r)
      (fun x hx hd => off x fun hit => hd ⟨closedBall_subset_ball (by linarith) hx,hit.2⟩)).2
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at est
    simpa only [growthConstant,show (1:ℝ)+3/2 = 5/2 by norm_num,mul_assoc] using est
  · have zero : ∀ x ∈ closedBall c r, |g x| = 0 := by
      intro x hx
      rw [off,abs_zero]
      intro hit
      apply inside
      have d := mem_closedBall.mp hx
      rw [dist_comm] at d
      rw [mem_ball]
      exact (dist_triangle _ x _).trans_lt (by linarith only [ha,hr',d,mem_ball.mp hit.1])
    rw [setIntegral_eq_zero_of_forall_eq_zero zero,ENNReal.ofReal_zero]
    exact bot_le

end JSPPenrose.CompactFlatHessian
