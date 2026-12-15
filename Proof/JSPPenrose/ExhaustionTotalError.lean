import JSPPenrose.ExhaustionBulkLower

/-! The integrated negative contribution vanishes uniformly over compact sets and choices of the limiting solution. -/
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

local instance ExhaustionTotalErrorMeas : MeasurableSpace M := borel M
local instance ExhaustionTotalErrorBorel : BorelSpace M := ⟨rfl⟩
variable {P}

open Deformation

theorem LocalLimit.bulk_integral_lower (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : 1 ≤ P.n * P.ε) (hβ : 3/4 < P.β)
    {K : Set M} (hc : IsCompact K) :
    -(∫ p, P.penaltyError P.n P.ε P.size P.δ P.τ p ∂data.volume) ≤
      ∫ p in K, P.bulk G.F G.Z p ∂data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  refine (neg_le_neg (P.penaltyError_on (n:=P.n) (ε:=P.ε) hβ P.nonneg P.hδ.1 P.hτ K)).trans ?_
  rw [← integral_neg]
  exact integral_mono (P.integrable_penaltyError hβ _ _ _ _ _).neg.integrableOn
    (G.continuous_bulk.continuousOn.integrableOn_compact hc) (G.bulk_lower hp he)

variable (P)

def withProfile {C n : ℝ} (hC : 0 ≤ C) (hn : 4 ≤ n) : ExhaustionData data :=
  { P with
    n := n, hn := hn, τ := capillarity P.ε n, hτ := capillarity_pos _ _,
    size := C * (1+n)^2, nonneg := mul_nonneg hC (sq_nonneg _) }

theorem uniform_bulk_lower (hβ : 3/4 < P.β) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ n : ℝ in atTop, ∀ hn : 4 ≤ n,
      let Q := P.withProfile hC hn
      ∀ G : Q.LocalLimit, ∀ K : Set M, IsCompact K →
        -η < ∫ p in K, Q.bulk G.F G.Z p ∂data.volume := by
  filter_upwards [(P.penaltyError_vanish hβ P.hε P.hδ.1 C).eventually (gt_mem_nhds hη),
    eventually_ge_atTop (1/P.ε)] with n h hnε
  intro hn Q G K hc
  exact (neg_lt_neg h).trans_le (G.bulk_integral_lower hp ((div_le_iff₀ P.hε).mp hnε) hβ hc)

end JSPPenrose.FixedProfileJet.ExhaustionData
