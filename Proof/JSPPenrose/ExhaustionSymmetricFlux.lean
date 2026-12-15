import JSPPenrose.ExhaustionActionParity

/-! Reflection makes the two outward fluxes equal at each radius. Each one is precisely half the bulk integral on the double. -/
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

local instance ExhaustionSymmetricFluxMeas : MeasurableSpace M := borel M
local instance ExhaustionSymmetricFluxBorel : BorelSpace M := ⟨rfl⟩
variable {P}

def LocalLimit.symmetric (G : P.LocalLimit) (J : SheetReflection data) : Prop :=
  J.Exchanges P.c P.b ∧ (∀ p, G.F (J.map p) = -G.F p) ∧ (∀ p, G.Z (J.map p) = G.Z p)

theorem LocalLimit.outFlux_equal (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) {R : ℝ} (hR : P.baseRadius < R) :
    G.outFlux P.c R = G.outFlux P.b R := by
  let : SigmaCompactSpace M := P.sigma_compact
  let : SecondCountableTopology (EuclideanHalfSpace 3) := by
    unfold EuclideanHalfSpace
    infer_instance
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hm := J.measure_preserving P.geom.interior
  have pre : J.map ⁻¹' P.b.chart.source = P.c.chart.source := Set.ext hs.1.1
  have c := G.end_action_limit P.c (by simp) hR
  have b := G.end_action_limit P.b (by simp) hR
  apply tendsto_nhds_unique (c.congr' _) b
  filter_upwards [self_mem_nhdsWithin] with d hd
  have ref := hm.setIntegral_preimage_emb J.map.measurableEmbedding
    (fun p => -G.action (P.radialCutoff R d) p) P.b.chart.source
  have eq := G.action_even J hs.2.1 hs.2.2 (P.cutoff_smooth hR.le hd)
    (P.cutoff_even J hs.1 R d)
  simpa only [pre,eq] using ref

theorem LocalLimit.outFlux_eq_half (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) {R : ℝ} (hR : P.baseRadius < R) :
    G.outFlux P.c R = (∫ p in P.cut R, P.bulk G.F G.Z p ∂data.volume) / 2 := by
  rw [← G.total_flux hR,← G.outFlux_equal hs hR]
  ring

theorem LocalLimit.outFlux_lower (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : 1 ≤ P.n * P.ε) (hβ : 3/4 < P.β) {R : ℝ} (hR : P.baseRadius < R) :
    -(∫ p, P.penaltyError P.n P.ε P.size P.δ P.τ p ∂data.volume) / 2 ≤ G.outFlux P.c R := by
  rw [G.outFlux_eq_half hs hR]
  exact div_le_div_of_nonneg_right (G.bulk_integral_lower hp he hβ (P.cut_compact R)) (by norm_num)

end JSPPenrose.FixedProfileJet.ExhaustionData
