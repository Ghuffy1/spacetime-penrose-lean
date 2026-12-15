import JSPPenrose.SupportSignedLeaves
import JSPPenrose.SupportConfinement

/-! Construction of the comparison with the original maximal region from the collar leaf and overlap data. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}

variable [T2Space M] [T2Space N]
  {b b' Δ : ℝ} {C : Set M} {J : SheetReflection data}

theorem signed_collar_comparison
    (hH : IsClosed H) (hF : IsCompact F) (hsep : Disjoint F (supportRegion base s b H))
    (hb : b ≤ 0) :
    ∃ δ > (0:ℝ), ∀ (data : SmoothInitialData M) (P : ExhaustionData data),
    ∀ᶠ r : ℝ in atTop, ∀ Ω C E L : Set M, ∀ A : Set N, ∀ B : CommonPatch data base,
    ∀ b' Δ : ℝ, 0 < Δ →
    SignedLeaves data s b Δ Ω C → SignedLeaves data (-s) b' Δ Ω E →
    IsClosed E → IsClosed L → IsClosed A → A ⊆ H → ExpansionBound base s (b+δ) A →
    (∀ p ∈ (Ω ∩ interior (P.cut r)) \ E, p ∈ L → p ∈ B.map.source ∧ B.map p ∈ H) →
    (∀ p ∈ (Ω ∩ interior (P.cut r)) \ E, p ∈ L → B.map p ∉ A → L ∈ 𝓝 p) →
    (∀ p ∈ (Ω ∩ interior (P.cut r)) \ E, p ∉ C → p ∈ L ∧ B.map p ∈ F) →
    ¬ NegativeSupportSet data s (b-Δ) Ω := by
  obtain ⟨δ,hδ,h⟩ := supportRegion_right hH hF hsep
  refine ⟨δ,hδ,fun data P => ?_⟩
  filter_upwards [P.outer_barrier] with r hR
  intro Ω C E L A B b' Δ hd ho hw he hl ha hi hA hg hr hc
  have hint : ∀ p ∈ Ω, (𝓡∂ 3).IsInteriorPoint p := fun p _ => P.geom.interior p
  let U : CollarComparison data Ω base H F s (b-Δ) (b+δ) :=
    ⟨B,interior (P.cut r),E,Ω ∩ C,L,A,isOpen_interior,he,hl,ha,hi,hA,
      hR Ω s (b-Δ) (by linarith only [hb,hd]),hw.reversed hint hb hd,
      ho.assigned hint hd,hg,hr,fun p hp hn => hc p hp (fun hh => hn ⟨hp.1.1,hh⟩)⟩
  exact U.excludes (by linarith only [hd,hδ]) (h _ le_rfl)

theorem TraceFamily.from_comparison (T : TraceFamily data)
    (hs : |s| = 1) (hΩ : ReflectiveSide J Ω)
    (hJ : ∀ i, ∀ p, (T.G i).F (J.map p) = -(T.G i).F p)
    (R : CollarComparison data Ω base H F s k b) (hk : k < 0) (hb : k ≤ b)
    (he : Disjoint F (supportRegion base s b H)) :
    ∀ᶠ i in atTop, ∀ p ∈ Ω, k < T.u s i p :=
  T.eventually_above hs hΩ hJ hk (R.excludes hb he)

end JSPPenrose.FixedProfileJet.ExhaustionData
