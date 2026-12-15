module

public import PhysicalHessianDecay

/-! Switching from a falling cap on the metric slope to the persistent affine branch. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set SmoothCoordinateChart FixedProfileJet CoupledWarp CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinate_derivative_of_metric_slope (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f : SpatialPoint → ℝ) (y : SpatialPoint) {m : ℝ} (hm : 0 ≤ m)
    (hnear : ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ 1/2)
    (hq : c.profileSlopeSquareInChart data f y ≤ m^2) : ‖fderiv ℝ f y‖ ≤ 2*m := by
  let A := Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹
  let v := gradient f y
  change inner ℝ v (A v) ≤ m^2 at hq
  have hrelative : |inner ℝ v (A v)-‖v‖^2| ≤ (1/2)*‖v‖^2 := by
    rw [show inner ℝ v (A v)-‖v‖^2 = inner ℝ v ((A-1) v) by simp [inner_sub_right]]
    calc _ ≤ ‖v‖*‖(A-1) v‖ := abs_real_inner_le_norm _ _
         _ ≤ ‖v‖*(‖A-1‖*‖v‖) := mul_le_mul_of_nonneg_left ((A-1).le_opNorm _) (norm_nonneg _)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hnear (sq_nonneg ‖v‖)]
  have hv : ‖v‖ = ‖fderiv ℝ f y‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
  rw [←hv]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by nlinarith only [(abs_le.mp hrelative).1,hq,sq_nonneg m])

/-- A force with one power of radius stays within a budget with exponent at most one. -/
theorem linear_force_below_power_budget {s R h L α : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hsR : s ≤ R) (hL : 0 ≤ L) (hα : α ≤ 1) (hload : R*h ≤ L*R^α) : s*h ≤ L*s^α := by
  have hp : s/R ≤ (s/R)^α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hs hR) ((div_le_one hR).mpr hsR) hα
  calc
    _ = (s/R)*(R*h) := by field_simp
    _ ≤ (s/R)*(L*R^α) := mul_le_mul_of_nonneg_left hload (div_nonneg hs.le hR.le)
    _ ≤ (s/R)^α*(L*R^α) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [Real.div_rpow hs.le hR.le]; field_simp [(Real.rpow_pos_of_pos hR α).ne']

/-- For the physical first trace equation it suffices to prove a single-scale
alternative while the slope cap holds. A first affine outcome controls every
later scale, even if the slope cap no longer holds there. The forcing size is
tested just on the outer ball. -/
theorem physical_affine_values_of_slope_dichotomy
    (scale floor ceiling matrixBound H : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) (hH : 0 ≤ H) :
    ∃ β > (0:ℝ), β < 1 ∧ ∃ tol > (0:ℝ),
    ∀ k, 0 < k → k < 1 → ∀ α, 0 < α → α ≤ β → ∀ L, 0 < L →
    ∃ C ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (Z f : SpatialPoint → ℝ) (K : TensorField) (a τ h : ℝ) (U : Set SpatialPoint)
      (center : SpatialPoint) (R σ : ℝ),
      let q := c.profileSlopeSquareInChart data f
      let cap := fun s : ℝ => ∀ y ∈ closedBall center s, q y ≤ (L*s^α)^2
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 0 < R → 0 < σ → σ ≤ tol → |a| ≤ 1 →
      0 ≤ h → R*h ≤ (L*R^α)*(σ*H) →
      (∀ y ∈ closedBall center R, chartTraceBoundsAt c data scale floor ceiling matrixBound
        tol h a τ hs Z f K y) → cap R →
      (∀ s, 0 < s → s ≤ R → cap s → cap (k*s) ∨
        ∃ (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ), (L*s^α)*(5/8) ≤ ‖p‖ ∧
          ∀ y ∈ closedBall center (k*s), |f y-(p (y-center)+b)| ≤ (L*s^α)*((k*s)*σ)) →
      ∀ r, 0 < r → r ≤ R → ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
        ∀ y ∈ closedBall center r, |f y-(p y+b)| ≤ C*r^(1+α) := by
  obtain ⟨β,hβ,hβ1,ρ,hρ,_,t,ht,decay⟩ :=
    physical_affine_decay_from_one_ball (M:=M) scale floor ceiling matrixBound H hs hM hH
  refine ⟨β,hβ,hβ1,min t (1/2),lt_min ht (by norm_num),?_⟩
  intro k hk hk1 α hα hαβ L hL
  let A := (L/k^α)*t/ρ^(1+β)
  let B := max (2*L) A
  have hB : 0 ≤ B := (show 0 ≤ 2*L by positivity).trans (le_max_left _ _)
  refine ⟨B/k^(1+α),div_nonneg hB (by positivity),?_⟩
  intro c data Z f K a τ h U center R σ q cap hU htarget hOU hZ hf hR hσ hσt ha hh hforce hg hcap hstep
  let good := fun s : ℝ => ∀ r, 0 < r → r ≤ s → ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
    ∀ y ∈ closedBall center r, |f y-(p y+b)| ≤ B*r^(1+α)
  have next (s : ℝ) (hs' : 0 < s) (hsR : s ≤ R) (hc : cap s) : cap (k*s) ∨ good (k*s) := by
    rcases hstep s hs' hsR hc with drop | ⟨p,b,hp,hpb⟩
    · exact Or.inl drop
    right
    have hks : 0 < k*s := mul_pos hk hs'
    have hks_s : k*s ≤ s := mul_le_of_le_one_left hs'.le hk1.le
    have hsub : closedBall center (k*s) ⊆ closedBall center R :=
      closedBall_subset_closedBall (hks_s.trans hsR)
    have hbudget := linear_force_below_power_budget hs' hR hsR (show 0 ≤ L*(σ*H) by positivity)
      (hαβ.trans hβ1.le) (hforce.trans_eq (by ring))
    have hθ : 0 < L*s^α := mul_pos hL (Real.rpow_pos_of_pos hs' α)
    have hθL : L*s^α ≤ (L/k^α)*(k*s)^α := by
      rw [Real.mul_rpow hk.le hs'.le]
      exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hk α).ne'])
    have hdec := decay c data Z f K a τ h U center (k*s) (L*s^α) σ p b hU htarget
      (hsub.trans hOU) hZ hf hks hθ hp hσ (hσt.trans (min_le_left _ _)) ha hh
      ((mul_le_mul_of_nonneg_right hks_s hh).trans (hbudget.trans_eq (by ring))) (by
        intro y hy
        obtain ⟨hm,hd,hfl,hce,hK,hcap',hΓ,htrace⟩ := hg y (hsub hy)
        exact ⟨hm.trans (min_le_left _ _),hd,hfl,hce,hK,hcap',hΓ,htrace,hpb y hy⟩)
    intro r hr hrks
    obtain ⟨p',b',_,hpb'⟩ := hdec r hr hrks
    refine ⟨p',b'-p' center,?_⟩
    intro y hy
    rw [show p' y+(b'-p' center)=p' (y-center)+b' by rw [map_sub]; ring]
    exact (hpb' y hy).trans ((affine_error_le_power hr hks hrks hρ hθ.le hθL hσ.le
      (hσt.trans (min_le_left _ _)) hαβ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  let rad := fun n : ℕ => R*k^n
  have hrad (n : ℕ) : 0 < rad n := mul_pos hR (pow_pos hk n)
  have hradR (n : ℕ) : rad n ≤ R := mul_le_of_le_one_right hR.le (pow_le_one₀ hk.le hk1.le)
  have alternatives (n : ℕ) : cap (rad n) ∨ good (rad n) := by
    induction n with
    | zero => simpa only [rad,pow_zero,mul_one] using Or.inl (b:=good R) hcap
    | succ n ih =>
      have heq : rad (n+1)=k*rad n := by dsimp only [rad]; rw [pow_succ]; ring
      rw [heq]
      rcases ih with hc | hd
      · exact next (rad n) (hrad n) (hradR n) hc
      · exact Or.inr (fun r hr hrk => hd r hr (hrk.trans (mul_le_of_le_one_left (hrad n).le hk1.le)))
  have hdouble : 2*(R/2)=R := by ring
  have hcont := affine_values_from_discrete_alternatives f center (R/2) k α B (half_pos hR) hk hk1 hα.le hB
    (by rw [hdouble]; exact fun y hy => (hf.contDiffAt (hU.mem_nhds (hOU hy))).differentiableAt (by norm_num))
    (by
      intro n
      dsimp only
      rw [hdouble]
      change (∀ x ∈ closedBall center (rad n), ‖fderiv ℝ f x‖ ≤ B*(rad n)^α) ∨ _
      rcases alternatives n with hc | hd
      · left
        intro x hx
        have hmet := (hg x (closedBall_subset_closedBall (hradR n) hx)).1.trans (min_le_right _ _)
        have hb := coordinate_derivative_of_metric_slope c data f x
          (m:=L*(rad n)^α) (by have := hrad n; positivity) hmet (hc x hx)
        calc _ ≤ _ := hb
             _ = (2*L)*(rad n)^α := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hrad n).le _)
      · exact Or.inr (hd (rad n) (hrad n) le_rfl))
  intro r hr hrR
  simpa only [show 2*(r/2)=r by ring] using hcont (r/2) (half_pos hr) (by linarith)

end JSPPenrose.FixedAxisFreezing
