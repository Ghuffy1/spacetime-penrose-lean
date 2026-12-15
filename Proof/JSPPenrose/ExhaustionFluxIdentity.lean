import JSPPenrose.ExhaustionFluxAverage
import JSPPenrose.ExhaustionCutoffLimit

/-! Exact divergence theorem on the closed two-ended truncation, with outward signs on both coordinate spheres. -/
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

local instance ExhaustionFluxIdentityMeas : MeasurableSpace M := borel M
local instance ExhaustionFluxIdentityBorel : BorelSpace M := ⟨rfl⟩
variable {P}

theorem LocalLimit.total_flux (G : P.LocalLimit) {R : ℝ} (hR : P.baseRadius < R) :
    G.outFlux P.c R + G.outFlux P.b R = ∫ p in P.cut R, P.bulk G.F G.Z p ∂data.volume := by
  have limit := (G.end_action_limit P.c (by simp) hR).add (G.end_action_limit P.b (by simp) hR)
  refine tendsto_nhds_unique (limit.congr' ?_) (P.integral_cutoff_limit hR G.continuous_bulk)
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (G.action_split hR hd).symm.trans
    (G.global_balance (P.cutoff_smooth hR.le hd) (P.cutoff_compact R hd))

theorem LocalLimit.total_flux_lower (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : 1 ≤ P.n * P.ε) (hβ : 3/4 < P.β)
    {R : ℝ} (hR : P.baseRadius < R) :
    -(∫ p, P.penaltyError P.n P.ε P.size P.δ P.τ p ∂data.volume) ≤
      G.outFlux P.c R + G.outFlux P.b R := by
  rw [G.total_flux hR]
  exact G.bulk_integral_lower hp he hβ (P.cut_compact _)

end JSPPenrose.FixedProfileJet.ExhaustionData
