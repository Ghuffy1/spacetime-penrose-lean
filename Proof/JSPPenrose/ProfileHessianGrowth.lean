import JSPPenrose.ProfileDerivativeModulus
import JSPPenrose.ProfileSlopeSymmetry
import JSPPenrose.UniformSlopeOscillation

/-! A common squared-Hessian growth bound for the actual metric flux. No Hölder modulus is required for the gradient of the prescribed field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open JSPPenrose.CoupledWarp

theorem profile_hessian_growth (p : SpatialPoint) (R ell mb sp S P : ℝ)
    (hr : 0 < R) (hl : 0 < ell) (hm : ell ≤ mb) (hs : 0 ≤ sp) (hf : 0 ≤ S) (hg : 0 ≤ P)
    (scale : ℝ) (h : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (density : SpatialPoint → ℝ)
    (T V K : ℝ) (hframe : Continuous frame) (hd : Continuous density) (hk : 0 ≤ K) :
    ∃ a > (0:ℝ), a ≤ R/8 ∧ a ≤ 1 ∧ ∃ L > (0:ℝ),
      ∀ u z : SpatialPoint → ℝ, (∀ x ∈ closedBall p R, |z x| ≤ V) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, |z x - z y| ≤ K * ‖x-y‖) →
      ChartFluxEquation p R ell mb sp S P u
        (metricProfileEllipticExtension scale h frame density z T) →
      ∀ c ∈ ball p (R/8), ChartHessianGrowth u c a L := by
  obtain ⟨δ,hδ,ctrl⟩ := ChartFluxEquation.hessian_energy_morrey (p := p) hr hl hm hs hf hg
  obtain ⟨ρ,hρ,modulus⟩ :=
    profile_derivative_modulus p R V K P hk scale h frame density T hframe hd δ hδ
  obtain ⟨r,hr',hr8,slopes⟩ :=
    ChartFluxEquation.slope_oscillation (p := p) hr hl hm hs hf hg ρ hρ
  let a := min 1 (min (ρ/2) (r/2))
  have ha : 0 < a := by dsimp only [a]; positivity
  have a1 : a ≤ 1 := min_le_left _ _
  have ar : 2*a ≤ r := by linarith only [show a ≤ r/2 from (min_le_right _ _).trans (min_le_right _ _)]
  have aρ : 2*a ≤ ρ := by linarith only [show a ≤ ρ/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have a8 : a ≤ R/8 := by linarith
  obtain ⟨L,hL,estimate⟩ := ctrl a ha a8 a1
  refine ⟨a,ha,a8,a1,L,hL,?_⟩
  intro u z zv zk E c hc
  have hc' : c ∈ ball p R := ball_subset_ball (by linarith) hc
  have hx' (x : SpatialPoint) (hx : x ∈ ball c (2*a)) : x ∈ closedBall p R :=
    ball_subset_closedBall (ball_subset_ball
      (by linarith : R/8 + 2*a ≤ R) (chart_near_center hc hx))
  apply estimate u _ E c hc
  apply E.tangent (hl.le.trans hm) (ρ := ρ) hc'
    (fun x _ v => (hasFDerivAt_metricProfileEllipticExtension scale h frame density z T x v).differentiableAt)
    (profile_slope_symmetric scale h frame density z T c _)
    (fun x hx => slopes u _ E c hc x (ball_subset_ball ar hx)) _ (by positivity)
  intro x hx v hv
  exact modulus z zv zk c (ball_subset_closedBall hc') x (hx' x hx) ((mem_ball.mp hx).trans_le aρ)
    _ (E.slope c hc') v hv

end JSPPenrose.CompactFlatHessian
