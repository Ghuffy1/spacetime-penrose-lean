import JSPPenrose.PhysicalTraceStrictSupport
import JSPPenrose.TraceStrictTest

/-! Every exterior support of a relaxed negative level obeys the signed expansion bound. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {x : ℕ → SpatialPoint}

variable (T : TraceFamily data) {s k : ℝ} {Ω : Set M}
  {c : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}


def ExpansionBound (data : SmoothInitialData M) (s k : ℝ) (D : Set M) : Prop :=
  ∀ c : SmoothCoordinateChart M, ∀ y ∈ c.chart.target, c.chart.symm y ∈ D →
    ∀ φ : SpatialPoint → ℝ, ContDiffAt ℝ 2 φ y → grad φ y ≠ 0 → φ y = 0 →
      (∀ᶠ z in 𝓝 y, c.chart.symm z ∈ D → φ z ≤ 0) → chartExpansion data c s φ y ≤ k

theorem TraceFamily.support (hs : |s| = 1) (hΩ : IsOpen Ω)
    (hzero : ∀ i, ∀ p ∈ frontier Ω, T.u s i p = 0) (hk : k < 0) :
    ExpansionBound data s k (relaxedLevel (T.u s) Ω k) := by
  intro c y hy h φ hφ hv hz hsep
  obtain ⟨hg,hh⟩ := strictTest_jets (c.metricInCoordinates data) hφ
  have hm := T.strict_support (φ:=strictTest φ y) hs hΩ hzero hk hy h
    (strictTest_reg hφ) (hg.trans_ne hv) ((strictTest_at φ y).trans hz)
    (hsep.mono fun _ he hn hp => strictTest_neg hn (he hp))
  unfold chartExpansion levelTest at hm ⊢
  rwa [hg,hh] at hm

theorem TraceFamily.violation (hs : |s| = 1) (hΩ : IsOpen Ω)
    (hzero : ∀ i, ∀ p ∈ frontier Ω, T.u s i p = 0) (hk : k < 0)
    (h : ∃ᶠ i in atTop, ∃ p ∈ Ω, T.u s i p ≤ k) :
    ∃ D : Set M, D.Nonempty ∧ IsCompact D ∧ D ⊆ closure Ω ∧ ExpansionBound data s k D :=
  ⟨relaxedLevel (T.u s) Ω k,relaxedLevel_nonempty hk (fun _ hb => T.tail hs hb) h,
    relaxedLevel_compact _ _ hk (fun _ hb => T.tail hs hb),relaxedLevel_closure _ _ _,
    T.support hs hΩ hzero hk⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
