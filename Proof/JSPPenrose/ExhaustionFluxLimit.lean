import JSPPenrose.ExhaustionSymmetricFlux

/-! The real end flux converges exactly when it is bounded above. An integrable correction makes the bulk nonnegative. -/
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

local instance ExhaustionFluxLimitMeas : MeasurableSpace M := borel M
local instance ExhaustionFluxLimitBorel : BorelSpace M := ⟨rfl⟩


theorem cover_measure : AECover data.volume atTop P.cut := by
  refine ⟨Eventually.of_forall ?_,fun r => (P.cut_compact r).measurableSet⟩
  intro p
  filter_upwards [P.covers_compact (isCompact_singleton (x:=p))] with r h
  exact interior_subset (h rfl)

variable {P}

theorem LocalLimit.flux_of_integrable (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) (hi : Integrable (P.bulk G.F G.Z) data.volume) :
    Tendsto (G.outFlux P.c) atTop (𝓝 ((∫ p, P.bulk G.F G.Z p ∂data.volume) / 2)) := by
  apply ((P.cover_measure.integral_tendsto_of_countably_generated hi).div_const 2).congr'
  filter_upwards [eventually_gt_atTop P.baseRadius] with R h using (G.outFlux_eq_half hs h).symm

theorem LocalLimit.integrable_of_flux_upper (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : 1 ≤ P.n * P.ε) (hβ : 3/4 < P.β) {B : ℝ}
    (hb : ∀ᶠ R in atTop, G.outFlux P.c R ≤ B) :
    Integrable (P.bulk G.F G.Z) data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  let E := P.penaltyError P.n P.ε P.size P.δ P.τ
  let f := P.bulk G.F G.Z
  have hi : Integrable E data.volume := P.integrable_penaltyError hβ _ _ _ _ _
  have hf (R : ℝ) : IntegrableOn f (P.cut R) data.volume :=
    G.continuous_bulk.continuousOn.integrableOn_compact (P.cut_compact R)
  have hn : ∀ᵐ p ∂data.volume, 0 ≤ (f + E) p := Eventually.of_forall fun p =>
    neg_le_iff_add_nonneg.mp (G.bulk_lower hp he p)
  have bound : ∀ᶠ R in atTop, (∫ p in P.cut R, (f + E) p ∂data.volume) ≤
      2 * B + ∫ p, E p ∂data.volume := by
    filter_upwards [hb,eventually_gt_atTop P.baseRadius] with R h hR
    simp only [Pi.add_apply]
    rw [integral_add (hf R) hi.integrableOn]
    apply add_le_add _ (P.penaltyError_on hβ P.nonneg P.hδ.1 P.hτ (P.cut R))
    rw [G.outFlux_eq_half hs hR] at h
    exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp h
  have h := P.cover_measure.integrable_of_integral_bounded_of_nonneg_ae _
    (fun r => (hf r).add hi.integrableOn) hn bound
  simpa only [add_sub_cancel_right] using h.sub hi

theorem LocalLimit.flux_limit_iff (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : 1 ≤ P.n * P.ε) (hβ : 3/4 < P.β) :
    (∃ L : ℝ, Tendsto (G.outFlux P.c) atTop (𝓝 L)) ↔
      (∃ B : ℝ, ∀ᶠ R in atTop, G.outFlux P.c R ≤ B) := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L+1,(h.eventually_lt_const (by linarith : L < L+1)).mono (fun _ t => t.le)⟩
  rintro ⟨B,h⟩
  exact ⟨_,G.flux_of_integrable hs (G.integrable_of_flux_upper hs hp he hβ h)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
