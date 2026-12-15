import JSPPenrose.TraceReflectiveSide

/-! A persistent violation yields a compact nonempty set of negative signed support expansion inside the selected open side. -/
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


variable {J : SheetReflection data}

def NegativeSupportSet (data : SmoothInitialData M) (s k : ℝ) (Ω : Set M) : Prop :=
  ∃ D : Set M, D.Nonempty ∧ IsCompact D ∧ D ⊆ Ω ∧ ExpansionBound data s k D

theorem TraceFamily.zero_frontier (s : ℝ) (hΩ : ReflectiveSide J Ω)
    (hJ : ∀ i, ∀ p, (T.G i).F (J.map p) = -(T.G i).F p)
    (i : ℕ) (p : M) (hp : p ∈ frontier Ω) : T.u s i p = 0 := by
  have h := hJ i p
  rw [hΩ.fixed _ hp] at h
  rw [u,show (T.G i).F p = 0 by linarith only [h],mul_zero]

theorem TraceFamily.obstruction (hs : |s| = 1) (hΩ : ReflectiveSide J Ω)
    (hJ : ∀ i, ∀ p, (T.G i).F (J.map p) = -(T.G i).F p) (hk : k < 0)
    (h : ∃ᶠ i in atTop, ∃ p ∈ Ω, T.u s i p ≤ k) :
    NegativeSupportSet data s k Ω := by
  obtain ⟨D,hd,hc,hi,he⟩ := T.violation hs hΩ.isOpen (T.zero_frontier s hΩ hJ) hk h
  exact ⟨D,hd,hc,hΩ.excludes hi he hk,he⟩

theorem TraceFamily.eventually_above (hs : |s| = 1) (hΩ : ReflectiveSide J Ω)
    (hJ : ∀ i, ∀ p, (T.G i).F (J.map p) = -(T.G i).F p) (hk : k < 0)
    (he : ¬ NegativeSupportSet data s k Ω) :
    ∀ᶠ i in atTop, ∀ p ∈ Ω, k < T.u s i p := by
  by_contra h
  apply he
  apply T.obstruction hs hΩ hJ hk
  exact (show ∃ᶠ i in atTop, ¬ ∀ p ∈ Ω, k < T.u s i p from not_eventually.mp h).mono
    fun _ hn => by push Not at hn; exact hn

end JSPPenrose.FixedProfileJet.ExhaustionData
