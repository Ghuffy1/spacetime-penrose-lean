import JSPPenrose.FrozenSecantEnergy

/-! An integral bound for signed densities dominated by a constant and a nonnegative local energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem density_integral_domination {C D : Set SpatialPoint} (hC : MeasurableSet C)
    (hD : MeasurableSet D) {g H : SpatialPoint → ℝ} (hg : Measurable g)
    (hi : IntegrableOn H D volume) (hn : ∀ x ∈ D, 0 ≤ H x)
    (small : ∀ x ∈ C, x ∈ D → |g x| ≤ H x) (off : ∀ x ∈ C, x ∉ D → g x = 0) :
    IntegrableOn g C volume ∧ (∫ x in C, |g x|) ≤ ∫ x in D, H x := by
  have mem := (integrable_indicator_iff hD).mpr hi
  have le (x : SpatialPoint) : ‖C.indicator g x‖ ≤ D.indicator H x := by
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx,Real.norm_eq_abs]
      by_cases hd : x ∈ D
      · rw [indicator_of_mem hd]
        exact small x hx hd
      rw [indicator_of_notMem hd,off x hx hd,abs_zero]
    rw [indicator_of_notMem hx,norm_zero]
    by_cases hd : x ∈ D
    · rw [indicator_of_mem hd]; exact hn x hd
    rw [indicator_of_notMem hd]
  have gi : Integrable (C.indicator g) volume :=
    mem.mono' (hg.indicator hC).aestronglyMeasurable (Eventually.of_forall le)
  refine ⟨(integrable_indicator_iff hC).mp gi,?_⟩
  rw [← integral_indicator hC,← integral_indicator hD]
  have same : C.indicator (fun x => |g x|) = fun x => ‖C.indicator g x‖ := by
    ext x; by_cases hx : x ∈ C <;> simp [hx]
  rw [same]
  exact integral_mono gi.norm mem le

theorem density_on_ball {C D : Set SpatialPoint} {c : SpatialPoint} {r W L : ℝ}
    (hC : MeasurableSet C) (hD : MeasurableSet D) (sub : D ⊆ ball c r)
    (hr : 0 < r) (hr1 : r ≤ 1) (hw : 0 ≤ W)
    {g Q : SpatialPoint → ℝ} (hg : Measurable g) (hi : IntegrableOn Q D volume)
    (hn : ∀ x, 0 ≤ Q x) (en : (∫ x in D, Q x) ≤ L * r^(5/2:ℝ))
    (small : ∀ x ∈ C, x ∈ D → |g x| ≤ W * (1 + Q x))
    (off : ∀ x ∈ C, x ∉ D → g x = 0) :
    IntegrableOn g C volume ∧
      (∫ x in C, |g x|) ≤ W * (Real.pi * 4/3 + L) * r^(5/2:ℝ) := by
  have one : IntegrableOn (fun _ : SpatialPoint => (1:ℝ)) D volume :=
    (integrableOn_const (measure_ne_top_of_subset sub measure_ball_ne_top))
  obtain ⟨m,h⟩ := density_integral_domination hC hD hg ((one.add hi).const_mul W)
    (fun x _ => mul_nonneg hw (add_nonneg zero_le_one (hn x))) small off
  refine ⟨m,h.trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul,integral_add one hi,setIntegral_const,
    smul_eq_mul,mul_one]
  have mv : volume.real D ≤ volume.real (ball c r) := measureReal_mono sub measure_ball_ne_top
  rw [volume_energy_ball c hr] at mv
  have pow : r^3 ≤ r^(5/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have vol := mv.trans (mul_le_mul_of_nonneg_right pow (by positivity : 0 ≤ Real.pi * 4/3))
  exact (mul_le_mul_of_nonneg_left (add_le_add vol en) hw).trans_eq (by ring)

end JSPPenrose.CompactFlatHessian
