module

public import ProfileEstimates.OuterHeight
public import JSPPenrose.EllipticMaximum
public import JSPPenrose.QuadraticRadiusHessian

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Elliptic Filter Metric Set
open scoped Topology RealInnerProductSpace ContDiff NNReal

def outerShell (R : ℝ) : Set SpatialPoint := {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}

def outerBarrier (R a : ℝ) (x : SpatialPoint) : ℝ := a * (R ^ 2 / 2 - quadraticRadius x)

/-- Compact comparison for a single smooth graph after freezing its
coefficients. Strict positivity of the reaction at each point suffices. -/
private theorem compare_on_shell (R : ℝ) (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (b : SpatialPoint → SpatialPoint) (c : SpatialPoint → ℝ) (v w : SpatialPoint → ℝ)
    (hv : ContinuousOn v (outerShell R)) (hw : ContinuousOn w (outerShell R))
    (hbd : ∀ x ∈ outerShell R, ‖x‖ = R / 2 ∨ ‖x‖ = R → v x ≤ w x)
    (hPDE : ∀ x, R / 2 < ‖x‖ → ‖x‖ < R →
      (A x : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧ (∀ ξ, 0 ≤ ⟪A x ξ, ξ⟫) ∧
      0 < c x ∧ ContDiffAt ℝ 2 v x ∧ ContDiffAt ℝ 2 w x ∧
      nondivOperator A b c v x ≤ nondivOperator A b c w x) :
    ∀ x ∈ outerShell R, v x ≤ w x := by
  have hcompact : IsCompact (outerShell R) := by
    have hid : outerShell R = closedBall (0 : SpatialPoint) R ∩ {x | R / 2 ≤ ‖x‖} := by
      ext x
      simp [outerShell, and_comm]
    rw [hid]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  intro x hx
  by_contra h
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn ⟨x, hx⟩ (hv.sub hw)
  have hpos : 0 < v y - w y := (sub_pos.mpr (lt_of_not_ge h)).trans_le (isMaxOn_iff.mp hmax x hx)
  have hbound := hbd y hy
  have hinner : R / 2 < ‖y‖ := lt_of_le_of_ne hy.1 fun he => (not_le_of_gt (sub_pos.mp hpos)) (hbound (Or.inl he.symm))
  have houter : ‖y‖ < R := lt_of_le_of_ne hy.2 fun he => (not_le_of_gt (sub_pos.mp hpos)) (hbound (Or.inr he))
  have hnb : outerShell R ∈ 𝓝 y := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hinner,
      continuous_norm.continuousAt.eventually_lt_const houter] with z hlo hup
    exact ⟨hlo.le, hup.le⟩
  obtain ⟨hA, hnonneg, hc, hv2, hw2, hL⟩ := hPDE y hinner houter
  have hd : IsLocalMax (fun z => v z + (-1) * w z) y := by
    simpa only [Pi.sub_def, neg_one_mul, ← sub_eq_add_neg] using hmax.isLocalMax hnb
  have hn := le_nondivOperator_of_isLocalMax (b := b) (c := c) hA hnonneg
    (hv2.add (contDiffAt_const.mul hw2)) hd
  rw [nondivOperator_add_smul A b c hv2 hw2] at hn
  nlinarith only [hn, hL, mul_pos hc hpos]

/-- The quadratic radial barrier bounds either sign on a source-free
annulus. Its curvatural hypothesis concerns only the quadratic radius.
The smoothness and ellipticity constants can depend on the individual graph. -/
theorem outer_quadratic_barrier (R a : ℝ) (ha : 0 ≤ a)
    (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (b : SpatialPoint → SpatialPoint)
    (c f : SpatialPoint → ℝ) (hf : ContinuousOn f (outerShell R))
    (hboundary : ∀ x ∈ outerShell R, ‖x‖ = R / 2 ∨ ‖x‖ = R → |f x| ≤ outerBarrier R a x)
    (hinterior : ∀ x, R / 2 < ‖x‖ → ‖x‖ < R →
      (A x : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧ (∀ ξ, 0 ≤ ⟪A x ξ, ξ⟫) ∧
      0 < c x ∧ ContDiffAt ℝ 2 f x ∧ nondivOperator A b c f x = 0 ∧
      nondivOperator A b (fun _ => 0) quadraticRadius x ≤ 0) :
    ∀ x ∈ outerShell R, |f x| ≤ outerBarrier R a x := by
  let w := outerBarrier R a
  have hw : ContDiff ℝ 2 w := contDiff_const.mul (contDiff_const.sub (quadraticRadius_contDiff.of_le (by norm_num)))
  have hwform : w = (fun x => a * (R ^ 2 / 2) + (-a) * quadraticRadius x) := by
    funext x
    dsimp only [w, outerBarrier]
    ring
  have hsigned (sign : ℝ) (hs : |sign| ≤ 1) : ∀ x ∈ outerShell R, sign * f x ≤ w x := by
    apply compare_on_shell R A b c _ w (continuousOn_const.mul hf) hw.continuous.continuousOn
    · intro x hx he
      calc
        _ ≤ |sign * f x| := le_abs_self _
        _ ≤ |f x| := by rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg (f x))
        _ ≤ _ := hboundary x hx he
    · intro x hi ho
      obtain ⟨hA, hn, hc, hf2, hzero, hrad⟩ := hinterior x hi ho
      refine ⟨hA, hn, hc, contDiffAt_const.mul hf2, hw.contDiffAt, ?_⟩
      have hleft := nondivOperator_add_smul A b c (contDiffAt_const (c := (0 : ℝ))) hf2 sign
      simp only [zero_add, nondivOperator_const, mul_zero, hzero] at hleft
      change nondivOperator A b c (fun y => sign * f y) x ≤ nondivOperator A b c w x
      rw [hleft, hwform, nondivOperator_add_smul A b c contDiffAt_const
        ((quadraticRadius_contDiff.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt), nondivOperator_const]
      have hlow : 0 ≤ R ^ 2 / 2 - quadraticRadius x := by
        dsimp only [quadraticRadius]
        nlinarith only [sq_lt_sq' (by linarith only [norm_nonneg x, ho] : -R < ‖x‖) ho]
      have hdecomp : nondivOperator A b c quadraticRadius x =
          nondivOperator A b (fun _ => 0) quadraticRadius x + c x * quadraticRadius x := by
        simp [nondivOperator]
      rw [hdecomp]
      nlinarith only [mul_nonneg (mul_nonneg hc.le ha) hlow,
        mul_nonneg ha (neg_nonneg.mpr hrad)]
  intro x hx
  apply abs_le.mpr
  constructor
  · have hh := hsigned (-1) (by norm_num) x hx
    linarith only [hh]
  · simpa only [one_mul] using hsigned 1 (by norm_num) x hx

/-- Differentiating the two-sided barrier from inside the shell bounds the
full differential at the Dirichlet sphere. No two-sided smooth extension
of the graph through the sphere is needed. -/
theorem outer_sphere_differential_le (R a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (f : SpatialPoint → ℝ) (x : SpatialPoint) (hx : ‖x‖ = R)
    (L : SpatialPoint →L[ℝ] ℝ) (hf : HasFDerivWithinAt f L (outerShell R) x)
    (hbound : ∀ y ∈ outerShell R, |f y| ≤ outerBarrier R a y) :
    ‖L‖ ≤ a * R := by
  have hxS : x ∈ outerShell R := ⟨by rw [hx]; linarith only [hR], hx.le⟩
  have hw0 : outerBarrier R a x = 0 := by simp only [outerBarrier, quadraticRadius, hx]; ring
  have hf0 : f x = 0 := abs_nonpos_iff.mp (hw0 ▸ hbound x hxS)
  have hcone (y : SpatialPoint) (hy : ‖y‖ ≤ R) : y - x ∈ posTangentConeAt (outerShell R) x := by
    have hset : outerShell R = closedBall (0 : SpatialPoint) R ∩ {z | R / 2 ≤ ‖z‖} := by
      ext z
      simp [outerShell, and_comm]
    have hnear : {z : SpatialPoint | R / 2 ≤ ‖z‖} ∈ 𝓝 x :=
      (continuous_norm.continuousAt.eventually_const_lt (by rw [hx]; linarith only [hR] : R / 2 < ‖x‖)).mono
        fun _ hz => hz.le
    change y - x ∈ tangentConeAt ℝ≥0 (outerShell R) x
    rw [hset, tangentConeAt_inter_nhds hnear]
    exact sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : SpatialPoint) R).segment_subset (by simpa using hx.le) (by simpa using hy))
  have hw := (((hasFDerivAt_quadraticRadius x).const_sub (R ^ 2 / 2)).const_mul a).hasFDerivWithinAt
    (s := outerShell R)
  have hdir (s : ℝ) (hs : |s| ≤ 1) (y : SpatialPoint) (hy : ‖y‖ ≤ R) :
      s * L (y - x) ≤ -a * ⟪x, y - x⟫ := by
    have hmax : IsMaxOn (fun z => s * f z - outerBarrier R a z) (outerShell R) x := by
      apply isMaxOn_iff.mpr
      intro z hz
      rw [hf0, mul_zero, hw0, sub_zero]
      apply sub_nonpos.mpr
      calc
        s * f z ≤ |s * f z| := le_abs_self _
        _ ≤ |f z| := by rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg (f z))
        _ ≤ _ := hbound z hz
    have hle := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos ((hf.const_mul s).sub hw) (hcone y hy)
    simpa only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      _root_.neg_apply, innerSL_apply_apply, mul_neg, ← neg_mul, sub_nonpos] using hle
  have hunit (v : SpatialPoint) (hv : ‖v‖ = 1) : L v ≤ a * R := by
    have hy : ‖R • v‖ ≤ R := by simp [norm_smul, abs_of_pos hR, hv]
    have hplus := hdir 1 (by norm_num) (R • v) hy
    have hminus := hdir (-1) (by norm_num) (-(R • v)) (by simpa only [norm_neg] using hy)
    simp only [map_sub, map_neg, map_smul, smul_eq_mul, one_mul, neg_one_mul,
      inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx] at hplus hminus
    exact (le_of_mul_le_mul_left (by nlinarith only [hplus, hminus] : R * L v ≤ R * (a * R)) hR)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg ha hR.le)
  intro v hv
  rw [Real.norm_eq_abs, abs_le]
  have hneg := hunit (-v) (by simpa only [norm_neg] using hv)
  rw [map_neg] at hneg
  exact ⟨by linarith only [hneg], hunit v hv⟩

/-- Converting the coordinate differential to a first jet in a chart with
inverse-metric entries bounded by two costs at most a factor of five. -/
theorem sqrt_slopeNormSq_le_five_norm (g : CovariantTensor) (j : Input)
    (L : SpatialPoint →L[ℝ] ℝ) (hg : ∀ i k, |g i k| ≤ 2)
    (hj : ∀ i, j.2.2.1 i = L (spatialDirection i)) :
    Real.sqrt (slopeNormSq g j) ≤ 5 * ‖L‖ := by
  have hentry (i : SpatialIndex) : |j.2.2.1 i| ≤ ‖L‖ := by
    rw [hj, ← Real.norm_eq_abs]
    simpa [spatialDirection] using L.le_opNorm (spatialDirection i)
  have ht (i k : SpatialIndex) : j.2.2.1 i * (g i k * j.2.2.1 k) ≤ ‖L‖ * (2 * ‖L‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hentry i) (mul_le_mul (hg i k) (hentry k) (abs_nonneg _) (by norm_num))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ => ht i k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hs : slopeNormSq g j ≤ (5 * ‖L‖) ^ 2 := by
    unfold slopeNormSq
    apply max_le (sq_nonneg _)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply hsum.trans
    norm_num
    nlinarith only [sq_nonneg ‖L‖]
  exact (Real.sqrt_le_iff).2 ⟨by positivity, hs⟩

/-- A uniform bound for the values on the inner annular face gives a
decaying outer slope and a strict height margin. These constants do not
use gradient or ellipticity bounds uniform over the family of solutions. -/
theorem eventually_outer_shell_height (scale epsilon B : ℝ) (hscale : 0 < scale)
    (hepsilon : 0 < epsilon) (hB : 0 ≤ B) :
    ∀ᶠ R : ℝ in atTop, ∀ (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
      (b : SpatialPoint → SpatialPoint) (c f : SpatialPoint → ℝ),
      ContinuousOn f (outerShell R) →
      (∀ y, ‖y‖ = R / 2 → |f y| ≤ B) → (∀ y, ‖y‖ = R → f y = 0) →
      (∀ y, R / 2 < ‖y‖ → ‖y‖ < R →
        (A y : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧ (∀ ξ, 0 ≤ ⟪A y ξ, ξ⟫) ∧
        0 < c y ∧ ContDiffAt ℝ 2 f y ∧ nondivOperator A b c f y = 0 ∧
        nondivOperator A b (fun _ => 0) quadraticRadius y ≤ 0) →
      ∀ (x : SpatialPoint) (g : CovariantTensor) (j : Input) (L : SpatialPoint →L[ℝ] ℝ),
      ‖x‖ = R → HasFDerivWithinAt f L (outerShell R) x →
      (∀ i k, |g i k| ≤ 2) → (∀ i, j.2.2.1 i = L (spatialDirection i)) → j.1 = 0 →
      Real.sqrt (slopeNormSq g j) ≤ 20 * B / R ∧
        -epsilon / 2 < height g scale hscale j ∧ height g scale hscale j ≤ 0 := by
  have hmargin := eventually_outer_height_margin scale epsilon (20 * B) 0 1
    hscale hepsilon (by norm_num) (by norm_num)
  filter_upwards [hmargin, eventually_gt_atTop (0 : ℝ)] with R hm hR
  intro A b c f hf hi ho hoperator x g j L hx hL hg hj hz
  let a := 4 * B / R ^ 2
  have ha : 0 ≤ a := div_nonneg (by positivity) (sq_nonneg _)
  have hface (y : SpatialPoint) (_ : y ∈ outerShell R) (hy : ‖y‖ = R / 2 ∨ ‖y‖ = R) :
      |f y| ≤ outerBarrier R a y := by
    rcases hy with hy | hy
    · apply (hi y hy).trans
      unfold outerBarrier quadraticRadius a
      rw [hy]
      field_simp [hR.ne']
      norm_num
      linarith only [hB]
    · rw [ho y hy, abs_zero]
      simp only [outerBarrier, quadraticRadius, hy]
      ring_nf
      exact le_rfl
  have hgrad := outer_sphere_differential_le R a hR ha f x hx L hL
    (outer_quadratic_barrier R a ha A b c f hf hface hoperator)
  have hcoef : 5 * (a * R) = 20 * B / R := by
    dsimp only [a]
    field_simp [hR.ne']
    ring
  have hs := (sqrt_slopeNormSq_le_five_norm g j L hg hj).trans
    ((mul_le_mul_of_nonneg_left hgrad (by norm_num : (0 : ℝ) ≤ 5)).trans_eq hcoef)
  refine ⟨hs, hm g j hz ?_⟩
  simpa only [add_zero, Real.rpow_neg_one, div_one, div_eq_mul_inv, inv_one, mul_one] using hs

end JSPPenrose.FixedProfileJet
