import JSPPenrose.ExhaustionIntegrableWeights
import JSPPenrose.PenaltyRates

/-! Integrating the pointwise error leaves only two fixed geometric constants. The error estimate is uniform over all measurable subdomains. -/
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

local instance ExhaustionDeficitMeas : MeasurableSpace M := borel M
local instance ExhaustionDeficitBorel : BorelSpace M := ⟨rfl⟩


open Deformation

def penaltyError (n ε size δ τ : ℝ) (p : M) : ℝ :=
  deficit n ε size δ τ (P.weight 4 p) (P.weight (2*P.β) p)

omit [T2Space M] in
theorem penaltyError_nonneg {n ε size δ τ : ℝ} (hC : 0 ≤ size) (hd : 0 < δ) (ht : 0 < τ) (p : M) :
    0 ≤ P.penaltyError n ε size δ τ p :=
  deficit_nonneg hC hd ht (P.weights.2.2.2 p).2.1.1

theorem integrable_penaltyError (hβ : 3/4 < P.β) (n ε size δ τ : ℝ) :
    Integrable (P.penaltyError n ε size δ τ) data.volume :=
  (P.weight_integrable.const_mul (firstCost n ε size)).add
    ((P.square_weights hβ).const_mul (squareCost n ε size δ τ))

theorem penaltyError_total (hβ : 3/4 < P.β) (n ε size δ τ : ℝ) :
    (∫ p, P.penaltyError n ε size δ τ p ∂data.volume) =
      firstCost n ε size * (∫ p, P.weight 4 p ∂data.volume) +
      squareCost n ε size δ τ *
        ∫ p, P.weight 4 p ^ 2 + P.weight (2*P.β) p ^ 2 ∂data.volume := by
  unfold penaltyError deficit
  rw [integral_add (P.weight_integrable.const_mul _) ((P.square_weights hβ).const_mul _),
    integral_const_mul,integral_const_mul]

theorem penaltyError_vanish (hβ : 3/4 < P.β) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (C : ℝ) :
    Tendsto (fun n : ℝ => ∫ p, P.penaltyError n ε (C*(1+n)^2) δ (capillarity ε n) p ∂data.volume)
      atTop (𝓝 0) := by
  simp_rw [P.penaltyError_total hβ]
  have h := ((firstCost_zero he C).mul_const (∫ p, P.weight 4 p ∂data.volume)).add
    ((squareCost_zero he hd C).mul_const
      (∫ p, P.weight 4 p ^ 2 + P.weight (2*P.β) p ^ 2 ∂data.volume))
  simpa using h

theorem penaltyError_on (hβ : 3/4 < P.β) {n ε size δ τ : ℝ}
    (hC : 0 ≤ size) (hd : 0 < δ) (ht : 0 < τ) (K : Set M) :
    (∫ p in K, P.penaltyError n ε size δ τ p ∂data.volume) ≤
      ∫ p, P.penaltyError n ε size δ τ p ∂data.volume :=
  setIntegral_le_integral (P.integrable_penaltyError hβ _ _ _ _ _)
    (Eventually.of_forall (P.penaltyError_nonneg hC hd ht))

end JSPPenrose.FixedProfileJet.ExhaustionData
