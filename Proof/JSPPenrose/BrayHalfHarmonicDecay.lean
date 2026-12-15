import JSPPenrose.BrayHalfScaledEquation

/-! A harmonic function of order r^(-q) has the same decay with two derivatives. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Diffuse.Capacity
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix.Norms.Elementwise
open CompactFlatHessian
variable {G A : TensorField} {L : SpatialPoint → SpatialPoint}
  {u : SpatialPoint → ℝ} {x z : SpatialPoint} {B R q r : ℝ}

theorem zoom_value (hq : 0 < q) (hB : 0 < B) (hr : 0 < r) (hz : ‖z‖ = 4 * r)
    (hx : x ∈ closedBall (0 : SpatialPoint) 2)
    (hu : |u (z + r • x)| ≤ B * ‖z + r • x‖^(-q)) :
    |scalarZoom q u z r x| ≤ B := by
  have h : r ≤ ‖z + r • x‖ := by
    linarith only [hr,(norm_affine_rescale_bounds z x r hr.le hz hx).1]
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr h (neg_nonpos.mpr hq.le)) hB.le)
  rw [scalarZoom,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr _)]
  calc
    _ ≤ r^q * (B * r^(-q)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = B := by rw [Real.rpow_neg hr.le,mul_left_comm,mul_inv_cancel₀
      (Real.rpow_pos_of_pos hr q).ne',mul_one]

theorem zoom_estimate (hq : 0 < q) (hB : 0 < B)
    (hg : TensorDecay 2 q (fun y => G y - 1))
    (hs : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ ∞ G x ∧ (G x).PosDef)
    (hu : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ ∞ u x ∧
      |u x| ≤ B * ‖x‖^(-q) ∧ coordinateLaplacian G u x = 0) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ z : SpatialPoint, ‖z‖ = 4 * r →
      ∀ k ≤ 2, (r^q * r^k) * ‖iteratedFDeriv ℝ k u z‖ ≤ C := by
  let b := max coeffBound B
  have hb : coeffBound ≤ b := le_max_left _ _
  obtain ⟨C,hC,hest⟩ := interior_bound (coeffBound_one.trans hb)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),uniform_metric_control hq hg hs,
    on_rescaled_balls hu] with r hr hm hv
  intro z hz k hk
  have hc (x) (hx : x ∈ closedBall (0:SpatialPoint) 2) :=
    (hm _ hz _ hx).interior hb
  have h₁ (x) (hx : x ∈ closedBall (0:SpatialPoint) 2) :
      ContDiffAt ℝ ∞ (scalarZoom q u z r) x :=
    contDiffAt_const.mul ((hv _ hz _ hx).1.comp x
      (contDiffAt_const.add (contDiffAt_id.const_smul r)))
  have h₂ (x) (hx : x ∈ closedBall (0:SpatialPoint) 2) : |scalarZoom q u z r x| ≤ b :=
    (zoom_value hq hB hr hz hx (hv _ hz _ hx).2.1).trans (le_max_right _ _)
  have h₃ (x) (hx : x ∈ closedBall (0:SpatialPoint) 2) :=
    equation_zoom q hr ((hv _ hz _ hx).1.of_le (by simp)) (hv _ hz _ hx).2.2
  have h := hest _ _ _ hc h₁ h₂ h₃ k hk
  have h₀ := (hv _ hz 0 (mem_closedBall_self (by norm_num))).1
  rw [iterated_zoom q hr (h₀.of_le (by simp)),smul_zero,add_zero,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ r^q * r^k)] at h
  exact h

theorem harmonic_decay (hq : 0 < q) (hB : 0 < B)
    (hg : TensorDecay 2 q (fun y => G y - 1))
    (hs : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ ∞ G x ∧ (G x).PosDef)
    (hu : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ ∞ u x ∧
      |u x| ≤ B * ‖x‖^(-q) ∧ coordinateLaplacian G u x = 0) :
    DerivativeDecay 2 q u := by
  obtain ⟨C,hC,he⟩ := zoom_estimate hq hB hg hs hu
  obtain ⟨R,hR⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop (0:ℝ)))
  have hr := (hR R le_rfl).2
  refine ⟨4^(q+2)*C,by positivity,4*R,by positivity,?_⟩
  intro k hk z hz
  let r := ‖z‖ / 4
  have hr₁ : R < r := by unfold r; linarith only [hz]
  have h : 0 < r := hr.trans hr₁
  have hn : ‖z‖ = 4*r := by unfold r; ring
  have h₁ := (hR r hr₁.le).1 z hn k hk
  rw [← Real.rpow_natCast r k,← Real.rpow_add h] at h₁
  rw [hn,Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),
    Real.mul_rpow (by norm_num) h.le]
  calc
    _ = 4^(q+(k:ℝ)) * (r^(q+(k:ℝ)) * ‖iteratedFDeriv ℝ k u z‖) := by ring
    _ ≤ 4^(q+(k:ℝ)) * C := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ 4^(q+2) * C := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (add_le_add_right (by exact_mod_cast hk : (k:ℝ) ≤ 2) q)) hC.le

end JSPPenrose.BrayHalf.Diffuse.Capacity
