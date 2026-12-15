import JSPPenrose.PhysicalNewtonTrace
import JSPPenrose.PhysicalSecondDecay

/-! Comparison with the corrected potential to attain the critical inverse-radius decay on moving domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem cut_signed_newton (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {s : ℝ} (hrate : 1/2 < P.rate) (hs : s ≠ 0) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ U : P.Solution, ∀ y : SpatialPoint,
      r < ‖y‖ → ‖y‖ < U.r → s * U.Z (e.chart.symm y) ≤ B * radial 1 y := by
  obtain ⟨σ,hσ,hs₁⟩ := exists_between (show (0:ℝ)<min 1 (min P.rate (2*P.rate-1)) by
    simp only [lt_min_iff]
    exact ⟨zero_lt_one,by linarith only [hrate],by linarith only [hrate]⟩)
  obtain ⟨hu,hv,hw⟩ := (show σ < 1 ∧ σ < P.rate ∧ σ < 2*P.rate-1 by simpa only [lt_min_iff] using hs₁)
  obtain ⟨m,hm,r₁,_,strength⟩ := end_strength hp he
    (show 0 < 1+(1+σ)/2 by positivity) (by linarith only [hu]) (by linarith only [hw]) hs
  obtain ⟨r₂,_,rad⟩ := end_newton_bound he hσ hv
  obtain ⟨r₃,_,equation⟩ := end_equations_outside hp he
  obtain ⟨C,_,L,bound⟩ := P.global_bounds
  obtain ⟨r₄,_,reg⟩ := P.exterior_region e he
  obtain ⟨A,_,k,hk,r₅,_,M,gb⟩ := P.cut_gradient_decay e he
  obtain ⟨r₆,hr₆,slope⟩ := W_small A hk 1
  obtain ⟨r,hr⟩ := exists_gt (max r₁ (max r₂ (max r₃ (max r₄ (max r₅ (max r₆ (max L M)))))))
  simp only [max_lt_iff] at hr
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,hL,hM⟩ := hr
  have hr' := hr₆.trans h₆
  have hν : 0 < (1+σ)*σ/2 := by positivity
  obtain ⟨B,hB,est⟩ := annulus_estimate P.endParameters C s zero_lt_one hr'.le hm hν (1+σ) (newton σ)
    (fun _ h => newton_smooth σ (zero_lt_one.trans_le h))
    (fun _ h => (newton_range hσ h).1)
  refine ⟨B*2,by positivity,r,zero_lt_one.trans hr',?_⟩
  intro U y hy hy'
  have ht (z : SpatialPoint) (hz : r ≤ ‖z‖) := (reg z (h₄.trans_le hz)).1
  obtain ⟨hc,hz⟩ := U.end_boundary he (zero_lt_one.trans hr') ht
  have step : B * newton σ y ≤ B*2 * radial 1 y := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (newton_range hσ (hr'.trans hy).le).2 hB.le
  apply le_trans _ step
  apply est (P.endFields e U.F U.Z) U.r hc hz _ y hy.le hy'
  intro z lo up
  have hZ := (bound U ((hL.trans_le lo).trans up).le _
    (U.end_closed he (ht z lo) up.le)).2.1
  have hg := gb U ((hM.trans_le lo).trans up).le z (h₅.trans_le lo) up
  have hw := slope z (h₆.le.trans lo) (U.F ∘ e.chart.symm)
    ((grad_norm _ _).trans hg)
  exact ⟨equation U z (h₃.trans_le lo) up,hZ,hw,
    strength U z (h₁.trans_le lo) up,rad U z (h₂.trans_le lo) up⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
