import JSPPenrose.ExhaustionFluxLimit

/-! For fixed floor and fixed fraction, every sufficiently large profile parameter gives a uniform bound on the negative end flux. The bound holds before taking a radius limit. -/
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


theorem uniform_flux_lower (hβ : 3/4 < P.β) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ n : ℝ in atTop, ∀ hn : 4 ≤ n,
      let Q := P.withProfile hC hn
      ∀ G : Q.LocalLimit, ∀ J : SheetReflection data, G.symmetric J →
        (∀ R > P.baseRadius, -η < G.outFlux P.c R) ∧
          ∀ L : ℝ, Tendsto (G.outFlux P.c) atTop (𝓝 L) → -η ≤ L := by
  filter_upwards [P.uniform_bulk_lower hβ hp hC (show 0<2*η by positivity)] with n h
  intro hn Q G J hs
  have lower (R : ℝ) (hR : P.baseRadius < R) : -η < G.outFlux P.c R := by
    rw [show P.c = Q.c from rfl,G.outFlux_eq_half hs hR,lt_div_iff₀ (by norm_num : (0:ℝ)<2)]
    rw [show -η * 2 = -(2*η) by ring]
    exact h hn G _ (P.cut_compact R)
  refine ⟨lower,fun L hL => ge_of_tendsto hL ?_⟩
  filter_upwards [eventually_gt_atTop P.baseRadius] with R hR using (lower R hR).le

end JSPPenrose.FixedProfileJet.ExhaustionData
