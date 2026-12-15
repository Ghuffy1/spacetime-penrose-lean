import JSPPenrose.PhysicalTraceLapse
import JSPPenrose.PhysicalUniformTraceDecay

/-! Sequences at a fixed positive floor parameter on one background with two common ends. -/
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


structure TraceFamily (data : SmoothInitialData M) where
  Q : ℕ → ExhaustionData data
  G : ∀ i, (Q i).LocalLimit
  c : ∀ i, (Q i).c = (Q 0).c
  b : ∀ i, (Q i).b = (Q 0).b
  ε : ℝ
  pos : 0 < ε
  same : ∀ i, (Q i).ε = ε
  scale : ∀ i, (Q i).τ = Deformation.capillarity ε (Q i).n
  escape : Tendsto (fun i => (Q i).n) atTop atTop
  lower : ∀ i p, -ε ≤ (Q i).height (G i).F (G i).Z p

variable (T : TraceFamily data) {s : ℝ}

def TraceFamily.u (s : ℝ) (i : ℕ) (p : M) : ℝ := s * (T.Q i).τ * (T.G i).F p

theorem TraceFamily.continuous (s : ℝ) (i : ℕ) : Continuous (T.u s i) :=
  continuous_const.mul (T.G i).regular.1.continuous

theorem TraceFamily.abs_eq (hs : |s| = 1) (i : ℕ) (p : M) :
    |T.u s i p| = |(T.Q i).τ * (T.G i).F p| := by
  rw [u,mul_assoc,abs_mul,hs,one_mul]

theorem TraceFamily.bounded (hs : |s| = 1) :
    ∃ C ≥ (0:ℝ), ∀ i p, |T.u s i p| ≤ C := by
  obtain ⟨C,hC,hb⟩ := global_trace_bound data (T.Q 0).geom.tensor_support
  refine ⟨C,hC,fun i p => ?_⟩
  rw [T.abs_eq hs]
  exact (T.G i).scaled_trace_bound hC hb p

theorem TraceFamily.tail (hs : |s| = 1) {k : ℝ} (hk : k < 0) :
    ∃ K : Set M, IsCompact K ∧ ∀ i p, T.u s i p ≤ k → p ∈ K := by
  obtain ⟨K,hK,h⟩ := compact_trace_levels (T.Q 0) (neg_pos.mpr hk)
  refine ⟨K,hK,fun i p hp => h (T.Q i) (T.c i) (T.b i) (T.G i) p ?_⟩
  rw [← T.abs_eq hs]
  exact (neg_le_neg hp).trans (neg_le_abs _)

theorem TraceFamily.ratios {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (p : ℕ → M) :
    Tendsto (fun i => (T.G (j i)).ratio (p i)) atTop (𝓝 0) :=
  ratio_zero (Q:=fun i => T.Q (j i)) (fun i => T.G (j i)) T.pos
    (fun i => T.same (j i)) (fun i => T.scale (j i)) (T.escape.comp hj) (fun i => T.lower (j i)) p

end JSPPenrose.FixedProfileJet.ExhaustionData
