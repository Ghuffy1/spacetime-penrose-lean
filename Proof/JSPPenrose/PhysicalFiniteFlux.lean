import JSPPenrose.PhysicalEndIntegrable
import JSPPenrose.ExhaustionFluxLimit

/-! Absolute integrability and the finite limiting outward flux on the symmetric double. -/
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

local instance PhysicalFiniteFluxMeas : MeasurableSpace M := borel M
local instance PhysicalFiniteFluxBorel : BorelSpace M := ⟨rfl⟩
variable {P}

theorem LocalLimit.integrable_bulk (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hrate : 1/2 < P.rate) :
    Integrable (P.bulk G.F G.Z) data.volume := by
  obtain ⟨r,hr⟩ := G.integrable_end hp (e:=P.c) (by simp) hrate
  obtain ⟨s,hs⟩ := G.integrable_end hp (e:=P.b) (by simp) hrate
  let D := chartOuterTail P.c r ∪ chartOuterTail P.b s
  have hc : IsCompact Dᶜ := isCompact_twoEndTruncation_of_one_cut P.c P.b P.geom.initial
    P.geom.first_exterior P.geom.second_exterior
  have hi : IntegrableOn (P.bulk G.F G.Z) D data.volume := hr.union hs
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  have hall := hi.union (G.continuous_bulk.continuousOn.integrableOn_compact hc)
  rwa [union_compl_self,integrableOn_univ] at hall

theorem LocalLimit.finite_flux (G : P.LocalLimit) {J : SheetReflection data}
    (hs : G.symmetric J) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (hrate : 1/2 < P.rate) :
    ∃ L : ℝ, Tendsto (G.outFlux P.c) atTop (𝓝 L) ∧ Tendsto (G.outFlux P.b) atTop (𝓝 L) := by
  have lim := G.flux_of_integrable hs (G.integrable_bulk hp hrate)
  exact ⟨_,lim,lim.congr' ((eventually_gt_atTop P.baseRadius).mono fun _ h =>
    G.outFlux_equal hs h)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
