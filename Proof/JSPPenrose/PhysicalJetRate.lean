import JSPPenrose.PhysicalJetBound
import JSPPenrose.ExteriorSlopeRate

/-! A joint inverse-square derivative estimate on each end of the limiting double. -/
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


theorem LocalLimit.end_jet_rate (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ →
      ‖hess (G.F ∘ e.chart.symm) x‖ + ‖Exterior.grad (G.Z ∘ e.chart.symm) x‖ ≤ C/‖x‖^2 := by
  obtain ⟨K,hK,R,_,hb⟩ := G.jet_bound hp he hrate
    (show (0:ℝ) < 3/2 by norm_num) (by norm_num) (by linarith only [hrate])
  obtain ⟨B,hB,r,hr,hz⟩ := G.inverse_decay hp he hrate
  obtain ⟨N,_,d,hd,s,_,hf⟩ := G.end_gradient_decay e he
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).const_mul N
  rw [mul_zero] at ht
  obtain ⟨t,h⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hB))
  let a := max (max r R) (max s t)
  refine ⟨8*rateConstant K B,by unfold rateConstant; positivity,?_⟩
  refine jet_rate (s:=a) (A:=P.endParameters.A (P.endFields e G.F G.Z))
    (f:=G.F ∘ e.chart.symm) (z:=G.Z ∘ e.chart.symm) hK hB
    (fun y hy => hb y (max_lt_iff.mp (max_lt_iff.mp hy).1).2) ?_
  intro y hy
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy
  have h₃ := (max_lt_iff.mp h₁).1
  obtain ⟨h₄,h₅⟩ := max_lt_iff.mp h₂
  constructor
  · have hp' := hz y h₃
    rwa [radial,Real.rpow_neg (norm_nonneg _),Real.rpow_one,← div_eq_mul_inv] at hp'
  · refine (grad_norm _ _).trans ((hf _ h₄).trans ?_)
    rw [le_div_iff₀ (hr.trans h₃)]
    have hn : N * (‖y‖^(1:ℝ) * Real.exp (-d*‖y‖)) < B := h _ h₅.le
    rw [Real.rpow_one,neg_mul] at hn
    linarith only [hn]

end JSPPenrose.FixedProfileJet.ExhaustionData
