module

public import InteriorTraceDecay

/-! Interior Hölder regularity of the first derivative and physical source growth. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- For every member of the solution family in a normalized interior chart,
the derivative of the first profile is uniformly Hölder. Its squared covariant
Hessian with the Riemannian volume density has power-decaying local Newtonian
potential. No norm of the derivative of the second field is among the data. -/
theorem interior_first_trace_regularities
    (scale floor ceiling M₀ G ν Vmax h : ℝ) (hs : 0 < scale) (hM : 0 ≤ M₀)
    (hG : 0 ≤ G) (hν : 0 < ν) (hVmax : 0 ≤ Vmax) (hh : 0 < h) :
    ∃ α > (0:ℝ), α < 1 ∧ ∃ r₀ > (0:ℝ), ∀ R, 0 < R → R ≤ r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V ⊆ c.chart.target →
    ∃ e > (0:ℝ), ∃ H ≥ (0:ℝ), ∃ E ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a τ : ℝ) (U : Set SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
      IsOpen U → U ⊆ c.chart.target →
      (∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y ∈ U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      (∀ x y, closedBall x R ⊆ U → closedBall y R ⊆ U → 2*dist x y ≤ R →
        ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ H*(dist x y)^α) ∧
      let density := fun y => c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
      let μ := volume.withDensity (fun y => ENNReal.ofReal (density y))
      ∀ center, closedBall center R ⊆ U → closedBall center R ⊆ V →
        ∀ r, 0 < r → 2*r ≤ R →
        (∫⁻ y in closedBall center r, ENNReal.ofReal (density y)) ≤ ENNReal.ofReal (E*r^(1+2*α)) ∧
        (∫⁻ y in ball center r, ENNReal.ofReal ((dist center y)⁻¹) ∂μ) ≤ ENNReal.ofReal (P*r^(2*α)) := by
  obtain ⟨α,hα,hα1,d,hd,s₀,hs₀,values⟩ := interior_affine_values_from_first_trace (M:=M)
    scale floor ceiling M₀ G ν Vmax h hs hM hG hν hVmax hh
  refine ⟨α,hα,hα1,min 1 s₀,lt_min one_pos hs₀,?_⟩
  intro R hR hRs c data V hV hVt
  obtain ⟨C,hC,decay⟩ := values R hR (hRs.trans (min_le_right _ _))
  obtain ⟨e,he,E,hE,energy⟩ := chart_intrinsic_hessian_morrey scale floor ceiling M₀ α C h
    hs hM hα1.le hC hh.le c data V hV hVt
  have hgap : 0 < 1-(1/2:ℝ)^α := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have hgap' : 0 < 1-(1/2:ℝ)^(2*α) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨min d e,lt_min hd he,2*(6*C/(1-(1/2:ℝ)^α))+4*C*(2:ℝ)^(1+α),by positivity,
    E,hE,2*E/(1-(1/2:ℝ)^(2*α)),by positivity,?_⟩
  intro D F Z a τ U f z hint hU htarg hdom hF hz ha hfirst hg
  have hf : ContDiffOn ℝ 2 f U := fun y hy => (hfirst c y (htarg hy) (hdom y hy)).1.contDiffWithinAt
  have hcenter (x) (hx : closedBall x R ⊆ U) : hasAffineValueBounds f x R C α :=
    decay c data D F Z a τ U x hint hU htarg hx hdom hF hz ha hfirst (fun y hy =>
      ⟨(hg y (hx hy)).1.trans (min_le_left _ _),(hg y (hx hy)).2⟩)
  constructor
  · intro x y hx hy hxy
    apply derivative_holder_of_affine_values f x y hC hα hxy _ _ (hcenter x hx) (hcenter y hy)
    · exact (hf.contDiffAt (hU.mem_nhds (hx (mem_closedBall_self hR.le)))).differentiableAt (by norm_num)
    · exact (hf.contDiffAt (hU.mem_nhds (hy (mem_closedBall_self hR.le)))).differentiableAt (by norm_num)
  intro density μ center hOU hOV
  have hm (s : ℝ) (hs' : 0 < s) (hsR : s ≤ R/2) :
      μ (closedBall center s) ≤ ENNReal.ofReal (E*s^(1+2*α)) := by
    have hR1 : R ≤ 1 := hRs.trans (min_le_left _ _)
    have h2 : 2*s ≤ R := by linarith
    have hsub : closedBall center (2*s) ⊆ closedBall center R := closedBall_subset_closedBall h2
    obtain ⟨p,b,hpb⟩ := hcenter center hOU (2*s) (by positivity) h2
    rw [show μ = volume.withDensity _ by rfl, withDensity_apply _ isClosed_closedBall.measurableSet]
    apply energy z F (c.tensorInCoordinates data) a τ U center s p b hU htarg (hsub.trans hOU)
      (hsub.trans hOV) hs' (by linarith) ha hz hf
    intro y hy
    have hyU := hOU (hsub hy)
    obtain ⟨hg',hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hg y hyU
    exact ⟨hg'.trans (min_le_right _ _),hd,hfl,hce,hK,hcap,hΓ,
      chart_trace_equation_of_classical_solution D data F Z a scale τ hs hfirst c y (htarg hyU) (hdom y hyU),
      hpb y hy,hF y hyU⟩
  intro r hr hrR
  have hr' : r ≤ R/2 := by linarith
  constructor
  · simpa only [μ,withDensity_apply _ isClosed_closedBall.measurableSet] using hm r hr hr'
  · have hp := newtonian_potential_le_of_morrey_radius μ center (R/2) E (2*α)
      (half_pos hR) hE (by positivity) hm hr hr'
    convert hp using 2
    ring

end JSPPenrose.FixedAxisFreezing
