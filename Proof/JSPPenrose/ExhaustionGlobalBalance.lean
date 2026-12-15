import JSPPenrose.ExhaustionActionSum
import JSPPenrose.ExhaustionLocalBalance

/-! Global divergence identity on the prepared double, tested by an arbitrary compactly supported smooth function. -/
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

local instance ExhaustionGlobalBalanceMeas : MeasurableSpace M := borel M
local instance ExhaustionGlobalBalanceBorel : BorelSpace M := ⟨rfl⟩
variable {P}

theorem LocalLimit.integrable_load (G : P.LocalLimit)
    {φ : M → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => P.bulk G.F G.Z p * φ p) data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (G.continuous_bulk.mul hφ).integrable_of_hasCompactSupport hc.mul_left

theorem LocalLimit.global_balance (G : P.LocalLimit) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    -(∫ p, G.action φ p ∂data.volume) = ∫ p, P.bulk G.F G.Z p * φ p ∂data.volume := by
  classical
  let : SigmaCompactSpace M := P.sigma_compact
  obtain ⟨I,c,f,k,t,_,s⟩ := exists_compact_interior_chart_partition (tsupport φ) hc
    (fun p _ => P.geom.interior p)
  let ψ (i : I) : M → ℝ := f i * φ
  have hs (i : I) : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (ψ i) := (f i).contMDiff.mul hφ
  have hk (i : I) : HasCompactSupport (ψ i) := (k i).mul_right
  have sum : φ = fun p => ∑ i, ψ i p := by
    funext p
    simp only [ψ,Pi.mul_apply,← Finset.sum_mul]
    by_cases h : p ∈ tsupport φ
    · rw [s p h,one_mul]
    rw [image_eq_zero_of_notMem_tsupport h,mul_zero]
  have eq (i : I) :
      (∫ p, G.action (ψ i) p ∂data.volume) = -(∫ p, P.bulk G.F G.Z p * ψ i p ∂data.volume) := by
    rw [G.local_balance (c i) (hs i) (hk i) (tsupport_mul_subset_left.trans (t i))]
    simp only [neg_mul,integral_neg]
  rw [sum]
  simp_rw [G.action_sum ψ hs,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => G.integrable_action (hs i) (hk i)),
    integral_finsetSum _ (fun i _ => G.integrable_load (hs i).continuous (hk i))]
  simp only [eq,Finset.sum_neg_distrib,neg_neg]

theorem LocalLimit.test_lower (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : 1 ≤ P.n * P.ε) (hβ : 3/4 < P.β) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (hr : ∀ p, φ p ∈ Icc (0:ℝ) 1) :
    -(∫ p, P.penaltyError P.n P.ε P.size P.δ P.τ p ∂data.volume) ≤
      -(∫ p, G.action φ p ∂data.volume) := by
  rw [G.global_balance hφ hc,← integral_neg]
  refine integral_mono (P.integrable_penaltyError hβ _ _ _ _ _).neg
    (G.integrable_load hφ.continuous hc) ?_
  intro p
  apply le_trans _ (mul_le_mul_of_nonneg_right (G.bulk_lower hp he p) (hr p).1)
  rw [neg_mul,neg_le_neg_iff]
  exact mul_le_of_le_one_right (P.penaltyError_nonneg P.nonneg P.hδ.1 P.hτ p) (hr p).2

end JSPPenrose.FixedProfileJet.ExhaustionData
