module

public import SlopeBudgets
public import GradientFromAffineDecay
public import ScaledPhysicalAffine
public import JSPPenrose.PhysicalEllipticity

/-! Uniform interior affine decay from the first trace equation and its physical bounds. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open GradientPhase
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

private theorem radius_for_background_errors (m t δ h D N : ℝ) (hm : 0 < m) (ht : 0 < t)
    (hδ : 0 < δ) (hh : 0 ≤ h) (hD : 0 ≤ D) (hN : 0 ≤ N) :
    ∃ r₀ > (0:ℝ), ∀ r, 0 < r → r ≤ r₀ →
      r*h ≤ m*t ∧ r*h ≤ δ ∧ r*(D*h) ≤ δ*m^2 ∧ r^2*(N*h^2) ≤ δ*m^2 := by
  let B := h+D*h+N*h^2+1
  let e := min (m*t) (min δ (δ*m^2))
  have hB : 0 < B := by dsimp only [B]; positivity
  have he : 0 < e := lt_min (mul_pos hm ht) (lt_min hδ (by positivity))
  refine ⟨min 1 (e/B),lt_min one_pos (div_pos he hB),?_⟩
  intro r hr hrr
  have hr1 := hrr.trans (min_le_left _ _)
  have hrB := (le_div_iff₀ hB).mp (hrr.trans (min_le_right _ _))
  have hd : 0 ≤ D*h := mul_nonneg hD hh
  have hn : 0 ≤ N*h^2 := mul_nonneg hN (sq_nonneg h)
  have hh' : r*h ≤ e := (mul_le_mul_of_nonneg_left (show h ≤ B by dsimp only [B]; linarith) hr.le).trans hrB
  have hfm : e ≤ δ*m^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hh'.trans (min_le_left _ _),hh'.trans ((min_le_right _ _).trans (min_le_left _ _)),
    (mul_le_mul_of_nonneg_left (show D*h ≤ B by dsimp only [B]; linarith) hr.le).trans (hrB.trans hfm),?_⟩
  have hrsq : r^2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  exact (mul_le_mul_of_nonneg_right hrsq hn).trans ((mul_le_mul_of_nonneg_left
    (show N*h^2 ≤ B by dsimp only [B]; linarith) hr.le).trans (hrB.trans hfm))

/-- The geometric pointwise conditions used on the chosen interior patch.
The curvature, connection, metric and volume bounds concern the background.
The capillary term and scalar value conditions use only the two profiles' values
and the height floor. -/
def interiorTraceBoundsAt (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν V h e τ : ℝ) (hs : 0 < scale)
    (z f : SpatialPoint → ℝ) (y : SpatialPoint) : Prop :=
  ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e ∧
  (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ M₀) ∧
  (∀ i, (c.metricInCoordinates data y) i i ≤ G) ∧
  ν ≤ c.volumeDensity data y ∧ c.volumeDensity data y ≤ V ∧
  floor ≤ c.profileHeightInChart data scale hs z f y ∧ z y ≤ ceiling ∧
  (∀ i j, |c.tensorInCoordinates data y i j| ≤ h) ∧ |τ*f y| ≤ h ∧
  (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
  (∀ i j, |coordinateRicci (c.metricInCoordinates data) y i j| ≤ h^2)

/-- Uniform power decay at every interior center for solutions of the first
geometric trace equation. The starting slope cap, the gradient-drop
alternative, the initial affine approximation and all of its improvements
are derived in the proof. -/
theorem interior_affine_values_from_first_trace
    (scale floor ceiling M₀ G ν V h : ℝ) (hs : 0 < scale) (hM : 0 ≤ M₀) (hG : 0 ≤ G)
    (hν : 0 < ν) (hV : 0 ≤ V) (hh : 0 < h) :
    ∃ α > (0:ℝ), α < 1 ∧ ∃ distortion > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∀ R, 0 < R → R ≤ r₀ → ∃ C ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (D : Set M) (F Z : M → ℝ) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      (∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y ∈ closedBall center R, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h
        distortion τ hs z f y) → hasAffineValueBounds f center R C α := by
  obtain ⟨β,hβ,hβ1,t,ht,switch⟩ := physical_affine_values_of_slope_dichotomy (M:=M)
    scale floor ceiling M₀ 1 hs hM zero_le_one
  obtain ⟨m₀,hm₀,cap⟩ := chart_metric_slope_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨κ,hκ,Λ,hΛ,ell⟩ := physical_deficit_ellipticity (M:=M) scale floor ceiling ν V hs hν hV
  obtain ⟨b,hb,N,hN,J,hJ,boch⟩ := physical_bochner_and_drift (M:=M) scale floor ceiling M₀ V hs hM hV
  let k := (1/16:ℝ)
  have hk : 0 < k := by norm_num [k]
  have hk1 : k < 1 := by norm_num [k]
  obtain ⟨δ,hδ,γ,hγ,_,step⟩ := ScaledSlope.scaled_drop_or_affine_with_margin (M:=M)
    κ Λ b G ν (k*t) hκ hΛ hb hG hν (mul_pos hk ht)
  obtain ⟨α,hα,hαβ,hα₂,hpay⟩ := exponent_for_squared_slope_drop hk hβ hγ
  have hα1 := hαβ.trans_lt hβ1
  obtain ⟨r₀,hr₀,hrad⟩ := radius_for_background_errors m₀ t δ h J N hm₀ ht hδ hh.le hJ hN
  refine ⟨α,hα,hα1,min t (1/16),lt_min ht (by norm_num),r₀,hr₀,?_⟩
  intro R hR hRmax
  let L := m₀/R^α
  have hL : 0 < L := div_pos hm₀ (Real.rpow_pos_of_pos hR α)
  have hLR : L*R^α = m₀ := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'
  obtain ⟨Cf,hCf,hvalue⟩ := switch k hk hk1 α hα hαβ L hL
  refine ⟨Cf,hCf,?_⟩
  intro c data D F Z a τ U center f z hint hU htarg hOU hdom hF hz ha hfirst hg
  let K := c.tensorInCoordinates data
  have hf : ContDiffOn ℝ 2 f U := fun y hy => (hfirst c y (htarg hy) (hdom y hy)).1.contDiffWithinAt
  have htrace (y : SpatialPoint) (hy : y ∈ U) : ChartTraceEquation c data scale τ a hs z f K y :=
    chart_trace_equation_of_classical_solution D data F Z a scale τ hs hfirst c y (htarg hy) (hdom y hy)
  obtain ⟨hload,hconnection,hdrift,herror⟩ := hrad R hR hRmax
  rw [←hLR] at hload hdrift herror
  have hload' : R*h ≤ (L*R^α)*(t*1) := by simpa only [mul_one] using hload
  apply hvalue c data z f K a τ h U center R t hU htarg hOU hz hf hR ht le_rfl ha hh.le hload'
  · intro y hy
    obtain ⟨hm,hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hg y hy
    exact ⟨hm.trans (min_le_left _ _),hd,hfl,hce,hK,hcap,hΓ,htrace y (hOU hy)⟩
  · intro y hy
    obtain ⟨_,_,_,_,_,hfl,hce,_,_,_,_⟩ := hg y hy
    rw [hLR]
    exact cap c data z f y (htarg (hOU hy)) hfl hce
  · intro s hs' hsR hcap
    let m := L*s^α
    have hm : 0 < m := mul_pos hL (Real.rpow_pos_of_pos hs' _)
    have hsub : closedBall center s ⊆ closedBall center R := closedBall_subset_closedBall hsR
    have hO : ball center s ⊆ closedBall center R := ball_subset_closedBall.trans hsub
    have hbound := forcing_budgets_on_subballs (h:=0) (D:=J*h) (F:=N*h^2) hR hs' hsR hL.le
      (mul_nonneg hN (sq_nonneg h)) hδ.le hα₂ hα1.le (by rw [mul_zero,hLR]; positivity) hdrift herror
    have hbnd (y : SpatialPoint) (hy : y ∈ ball center s) := by
      obtain ⟨_,hd,_,_,hvol,hfl,hce,hK,hcap',_,hRic⟩ := hg y (hO hy)
      have hyU := hOU (hO hy)
      exact boch h hh D data F Z a τ ha hfirst c y (htarg hyU) (hdom y hyU) (hF y hyU)
        hd hK hRic hfl hce hcap' hvol
    have he (y : SpatialPoint) (hy : y ∈ ball center s) := by
      obtain ⟨hn,_,_,hν',hV',hfl,hce,_,_,_,_⟩ := hg y (hO hy)
      have hn' : ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ 1/2 :=
        (hn.trans (min_le_right _ _)).trans (by norm_num)
      exact ell c data f z y (htarg (hOU (hO hy))) hn' hν' hV' hfl hce
    have hBc := (physical_deficit_coefficients_continuous c data scale τ a hs hU htarg f z hf hz).2
    have hresult := step c data hint U hU htarg center s m hs' hm (hsub.trans hOU) F scale τ a hs z K hF
      (fun y hy => htrace y (hOU (hO hy))) (hBc.mono (hsub.trans hOU)) (fun y hy => hcap y (ball_subset_closedBall hy))
      (fun y hy => (he y hy).1) (fun y hy => (he y hy).2)
      (fun y hy => (mul_le_mul_of_nonneg_left (hbnd y hy).2 hs'.le).trans hbound.2.1)
      (fun y hy => by
        have hp := mul_le_mul_of_nonneg_left (hbnd y hy).1 (sq_nonneg s)
        have herr : s^2*(N*h^2) ≤ δ*m^2 := hbound.2.2
        linarith only [hp,herr])
      (fun y hy => (hg y (hO hy)).1.trans (min_le_right _ _))
      (fun y hy => (hg y (hO hy)).2.2.2.1)
      (fun y hy => (hg y (hO hy)).2.2.1)
      (fun y hy i j l => (mul_le_mul_of_nonneg_left ((hg y (hO hy)).2.2.2.2.2.2.2.2.2.1 i j l)
        hs'.le).trans ((mul_le_mul_of_nonneg_right hsR hh.le).trans hconnection))
    rcases hresult with drop | ⟨p,b₀,hp,_,hpb⟩
    · left
      intro y hy
      have hin : k*s < s/4 := by dsimp only [k]; linarith
      have hd := drop y (closedBall_subset_ball hin hy)
      calc _ ≤ (1-γ)*m^2 := hd
           _ ≤ (k^α)^2*m^2 := mul_le_mul_of_nonneg_right hpay (sq_nonneg m)
           _ = (L*(k*s)^α)^2 := by rw [Real.mul_rpow hk.le hs'.le]; dsimp only [m]; ring
    · right
      refine ⟨p,b₀+p center,by simpa only [mul_comm (5/8:ℝ)] using hp,?_⟩
      intro y hy
      have hr : k*s=s/16 := by dsimp only [k]; ring
      rw [hr] at hy
      rw [show p (y-center)+(b₀+p center)=p y+b₀ by rw [map_sub]; ring]
      exact (hpb y hy).trans_eq (by dsimp only [m]; ring)

end JSPPenrose.FixedAxisFreezing
