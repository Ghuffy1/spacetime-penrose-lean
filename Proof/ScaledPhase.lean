module
public import ScaledSlopeFlux
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.ScaledSlope
open MeasureTheory Filter Set Metric NormedSpace Manifold SmoothCoordinateChart FixedProfileJet
open GradientDrop GradientPhase
open scoped Manifold Topology ContDiff ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem phase_ball_volume (x : SpatialPoint) {r : ℝ} (hr : 0<r) :
    volume.real (ball x r) = r^3 * (Real.pi*4/3) := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]

/-- Either the squared gradient drops by a uniform factor on the inner
quarter ball or the low-slope phase occupies an arbitrarily small normalized
volume. Both thresholds precede the spatial radius and slope budget. -/
theorem scaled_actual_drop_or_small_phase [T2Space M] (κ Λ level mass : ℝ)
    (hκ : 0<κ) (hΛ : 0≤Λ) (hl : 0<level) (hlev : level≤1) (hMass : 0<mass) :
    ∃ δ > (0:ℝ), ∃ γ > (0:ℝ), γ<1 ∧
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
    ∀ (U : Set SpatialPoint) (_ : IsOpen U) (_ : U⊆c.chart.target)
      (center : SpatialPoint) (r m : ℝ) (_ : 0<r) (_ : 0<m) (_ : closedBall center r ⊆ U)
      (scale τ a : ℝ) (hscale : 0<scale) (f Z : SpatialPoint → ℝ) (K : TensorField),
      ContDiffOn ℝ 2 f U → (∀ y∈ball center r, ChartTraceEquation c data scale τ a hscale Z f K y) →
      let q := c.profileSlopeSquareInChart data f
      let A := chartDeficitPrincipal c data scale hscale f Z
      let B := chartDeficitDrift c data scale τ a hscale f Z K
      ContinuousOn B (closedBall center r) → (∀ y∈ball center r, q y ≤ m^2) →
      (∀ y∈ball center r, ‖A y‖≤Λ) → (∀ y∈ball center r, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y∈ball center r, r*‖B y‖ ≤ δ*m^2) →
      (∀ y∈ball center r, -(δ*m^2) ≤ r^2*c.bochnerDivergenceDensity data f y) →
      (∀ y∈ball center (r/4), q y ≤ (1-γ)*m^2) ∨
        (volume.restrict (ball center (r/2))).real {y | level*m^2 ≤ m^2-q y} < mass*r^3 := by
  obtain ⟨σ,hσ,θ,hθ,hθ1,hphase⟩ := exists_chart_small_phase (M:=M) κ Λ mass hκ hΛ hMass
  let V := (Real.pi*4/3)^(1/6:ℝ)
  have hV : 0≤V := Real.rpow_nonneg (by positivity) _
  let δ := (σ*level)/(2*(V+1))
  have hδ : 0<δ := div_pos (mul_pos hσ hl) (by positivity)
  have hδ' : δ*(2*(V+1)) = σ*level := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hδ,level*θ,mul_pos hl hθ,lt_of_le_of_lt (by nlinarith only [hlev,hθ, mul_nonneg (sub_nonneg.mpr hlev) hθ.le] : level*θ ≤ θ) hθ1,?_⟩
  intro c data hint U hU hu center r m hr hm hclose scale τ a hscale f Z K hf htrace q A B hB hq hA hκA hd hb
  by_cases hdrop : ∀ y∈ball center (r/4), q y ≤ (1-level*θ)*m^2
  · exact Or.inl hdrop
  right
  push Not at hdrop
  obtain ⟨x,hx,hnear⟩ := hdrop
  have h6 : (volume.real (ball center r))^(1/6:ℝ) = r^(1/2:ℝ)*V := by
    rw [phase_ball_volume center hr,Real.mul_rpow (pow_nonneg hr.le _) (by positivity),
      ←Real.rpow_natCast_mul hr.le]
    norm_num [V]
  have hsize : r^(1/2:ℝ) * ((δ*m^2/r + (δ*m^2/r^2)*r/3) *
      (volume.real (ball center r))^(1/6:ℝ)) ≤ σ*(level*m^2) := by
    rw [h6]
    have hp : r^(1/2:ℝ)*r^(1/2:ℝ)=r := by rw [←Real.rpow_add hr]; norm_num
    have hab : δ*m^2/r + (δ*m^2/r^2)*r/3 = ((4/3)*δ*m^2)/r := by field_simp; ring
    rw [hab]
    calc
      _ = ((4/3)*δ*m^2)*V := by
        calc
          _ = (r^(1/2:ℝ)*r^(1/2:ℝ))*(((4/3)*δ*m^2)/r)*V := by ring
          _ = _ := by rw [hp]; field_simp
      _ ≤ _ := by nlinarith only [hδ',mul_nonneg hδ.le hV,hδ.le,
        mul_nonneg (show 0≤σ*level-(4/3)*δ*V by nlinarith only [hδ',mul_nonneg hδ.le hV,hδ.le]) (sq_nonneg m)]
  have hd' (y) (hy : y∈ball center r) : ‖B y‖≤δ*m^2/r := by
    exact (le_div_iff₀ hr).2 (by simpa only [mul_comm r] using hd y hy)
  have hb' (y) (hy : y∈ball center r) : -(δ*m^2/r^2)≤c.bochnerDivergenceDensity data f y := by
    rw [← neg_div,div_le_iff₀ (sq_pos_of_pos hr)]
    simpa only [mul_comm (r^2)] using hb y hy
  exact hphase c data hint U hU hu center r (level*m^2) (δ*m^2/r^2) (δ*m^2/r) hr (by positivity)
    (by positivity) (by positivity) hclose scale τ a (m^2) hscale f Z K hf htrace hB
    (fun y hy => sub_nonneg.mpr (hq y hy)) hA hκA hd' hb' hsize
    ⟨x,hx,by change m^2-q x < _; nlinarith only [hnear]⟩

end JSPPenrose.ScaledSlope
#print axioms JSPPenrose.ScaledSlope.scaled_actual_drop_or_small_phase
