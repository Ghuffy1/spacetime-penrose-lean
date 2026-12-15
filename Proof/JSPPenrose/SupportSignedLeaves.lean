import JSPPenrose.SupportOpposite

/-! A continuous leaf order and separate regular leaf equations suffice on both sides of a seam. -/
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

variable {b b' Δ : ℝ} {C : Set M}

def SignedLeaves (data : SmoothInitialData M) (s b Δ : ℝ) (Ω C : Set M) : Prop :=
  ∃ r : M → ℝ, ContinuousOn r C ∧
    ∀ p ∈ Ω ∩ C, ∃ f : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p ∧
      mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧
      data.levelMeanCurvature f p + s * data.levelTensorTrace f p ∈ Icc (b-Δ/4) (Δ/4) ∧
      ∀ᶠ q in 𝓝 p, q ∈ Ω →
        (q ∈ C → r q ≤ r p → f q ≤ f p) ∧ ((q ∈ C → r p ≤ r q) → f p ≤ f q)

theorem SignedLeaves.assigned (h : SignedLeaves data s b Δ Ω C)
    (hi : ∀ p ∈ Ω, (𝓡∂ 3).IsInteriorPoint p) (hd : 0 < Δ) :
    LeafBarrier data s (b - Δ) (Ω ∩ C) (Ω ∩ C) := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr.mono inter_subset_right,?_⟩
  intro p hp
  obtain ⟨f,hf,hv,he,ht⟩ := h p hp.1
  refine ⟨hi p hp.1.1,f,hf,hv,?_,?_⟩
  · linarith only [hd,he.1]
  · filter_upwards [ht] with q hq h' hu
    exact (hq h'.1).1 h'.2 (hu h')

theorem SignedLeaves.reversed (h : SignedLeaves data (-s) b' Δ Ω C)
    (hi : ∀ p ∈ Ω, (𝓡∂ 3).IsInteriorPoint p) (hb : b ≤ 0) (hd : 0 < Δ) :
    LeafBarrier data s (b - Δ) Ω C := by
  obtain ⟨r,hr,h⟩ := h
  apply opposite_leaf_barrier r hr
  intro p hp
  obtain ⟨f,hf,hv,he,ht⟩ := h p hp
  refine ⟨hi p hp.1,f,hf,hv,?_,?_⟩
  · linarith only [hd,hb,he.2]
  · exact ht.mono fun _ h' hq => (h' hq).2

theorem empty_signed_leaves (data : SmoothInitialData M) (s b Δ : ℝ) (Ω : Set M) :
    SignedLeaves data s b Δ Ω ∅ :=
  ⟨fun _ => 0,continuousOn_const,fun _ hp => (notMem_empty _ hp.2).elim⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
