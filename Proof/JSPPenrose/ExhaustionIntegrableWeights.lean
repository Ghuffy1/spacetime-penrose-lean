import JSPPenrose.ExhaustionWeightTransfer

/-! The inverse fourth power weight is integrable, and the second weight is square integrable for every exponent greater than three quarters. -/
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

local instance ExhaustionIntegrableWeightsMeas : MeasurableSpace M := borel M
local instance ExhaustionIntegrableWeightsBorel : BorelSpace M := ⟨rfl⟩


omit [T2Space M] in
theorem end_weights (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    ∃ R : ℝ, ∀ y : SpatialPoint, R < ‖y‖ →
      P.weight 4 (e.chart.symm y) ≤ ‖y‖^(-(4:ℝ)) ∧
      P.weight (2*P.β) (e.chart.symm y) ≤ ‖y‖^(-2*P.β) := by
  obtain ⟨_,_,_,_,out⟩ := physical_two_end_penalty_weights P.c P.b P.geom.disjoint P.r₁ P.r₂
    P.β P.hβ P.geom.first_exterior P.geom.second_exterior P.geom.core
  refine ⟨max 1 (max P.r₁ P.r₂)+1,?_⟩
  intro y hy
  obtain ⟨_,a,_,b⟩ := (out e he).2.2 y hy
  exact ⟨a,b⟩

theorem weight_integrable : Integrable (P.weight 4) data.volume := by
  apply P.integrable_two_ends _ P.weights.2.1 (by norm_num : (3:ℝ)<4)
  intro e he
  obtain ⟨R,out⟩ := P.end_weights e he
  refine ⟨R,?_⟩
  intro y hy
  rw [abs_of_nonneg (P.weights.2.2.2 _).2.1.1]
  exact (out y hy).1

theorem weight_square_integrable (hβ : 3/4 < P.β) :
    Integrable (fun p => P.weight (2*P.β) p ^ 2) data.volume := by
  apply P.integrable_two_ends _ (P.weights.2.2.1.pow 2) (by linarith only [hβ] : 3<4*P.β)
  intro e he
  obtain ⟨R,out⟩ := P.end_weights e he
  refine ⟨max 0 R,?_⟩
  intro y hy
  obtain ⟨hpos,hy'⟩ := max_lt_iff.mp hy
  rw [abs_of_nonneg (sq_nonneg _),show -(4*P.β) = -2*P.β + -2*P.β by ring]
  rw [Real.rpow_add hpos,← pow_two]
  exact pow_le_pow_left₀ (P.weights.2.2.2 _).2.2.1 (out y hy').2 _

theorem square_weights (hβ : 3/4 < P.β) :
    Integrable (fun p => P.weight 4 p ^ 2 + P.weight (2*P.β) p ^ 2) data.volume := by
  have h : Integrable (fun p => P.weight 4 p ^ 2) data.volume := by
    apply P.weight_integrable.mono' (P.weights.2.1.pow 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    obtain ⟨a,b⟩ := (P.weights.2.2.2 p).2.1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_of_le_one_right a b
  exact h.add (P.weight_square_integrable hβ)

end JSPPenrose.FixedProfileJet.ExhaustionData
