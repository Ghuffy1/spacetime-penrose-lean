import JSPPenrose.PhysicalRegularEnd
import JSPPenrose.ExteriorZeroScale

/-! On each limiting physical end, every component of the first field Hessian is smaller than any inverse power. -/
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


theorem power_from_exponential {f : SpatialPoint → ℝ} {B d r : ℝ}
    (hd : 0 < d) (hf : ∀ y : SpatialPoint, r < ‖y‖ → ‖f y‖ ≤ B * Real.exp (-(d*‖y‖))) (p : ℝ) :
    EndSmall p f := by
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p d hd).comp
    (tendsto_norm_cocompact_atTop (E:=SpatialPoint))).const_mul B
  rw [mul_zero] at hlim
  apply small_iff.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
  simp only [Function.comp_apply,neg_mul]
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hf y hy) (Real.rpow_nonneg (norm_nonneg _) _)

theorem LocalLimit.end_powers (G : P.LocalLimit)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    let U := P.endFields e G.F G.Z
    (∀ p, EndSmall p U.f) ∧ ∀ p i, EndSmall p (partialD i U.f) := by
  intro U
  obtain ⟨A,_,a,ha,s,_,hs⟩ := G.end_decay e he
  obtain ⟨B,_,b,hb,r,_,hr⟩ := G.end_gradient_decay e he
  refine ⟨power_from_exponential (B:=A) (r:=s) ha hs,fun p i =>
    power_from_exponential (B:=B) (r:=r) hb (fun y hy => ?_) p⟩
  exact ((fderiv ℝ U.f y).unit_le_opNorm _ (unit_direction i).le).trans (hr _ hy)

theorem LocalLimit.end_hessian_powers (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    (p : ℝ) (i j : SpatialIndex) :
    EndSmall p (fun x => hess (G.F ∘ e.chart.symm) x i j) := by
  have h := G.regular_end hp he hrate (by norm_num : (0:ℝ)<1/2) (by norm_num) hrate
  obtain ⟨hf,hv⟩ := G.end_powers he
  exact (h.stationary (P.end_conditions e he).2 hrate).hessian_powers hf hv p i j

end JSPPenrose.FixedProfileJet.ExhaustionData
