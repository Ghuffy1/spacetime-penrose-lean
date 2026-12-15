import JSPPenrose.SupportMarginal

/-! Ordered collar leaves exclude support sets by testing at the last leaf that meets the compact set. -/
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

def LeafBarrier (data : SmoothInitialData M) (s k : ℝ) (W C : Set M) : Prop :=
  ∃ r : M → ℝ, ContinuousOn r C ∧
    ∀ p ∈ W ∩ C, (𝓡∂ 3).IsInteriorPoint p ∧
      ∃ f : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p ∧ mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧
        k < data.levelMeanCurvature f p + s * data.levelTensorTrace f p ∧
          ∀ᶠ q in 𝓝 p, q ∈ W → (q ∈ C → r q ≤ r p) → f q ≤ f p

variable {W C : Set M}

theorem LeafBarrier.excludes (h : LeafBarrier data s k W C)
    (hb : ExpansionBound data s k D) (hi : D ⊆ W) (hc : IsCompact (D ∩ C)) :
    Disjoint D C := by
  obtain ⟨r,hr,h⟩ := h
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hn
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hn)
    (hr.mono inter_subset_right)
  obtain ⟨hp',f,hf,hv,hk,he⟩ := h p ⟨hi hp.1,hp.2⟩
  apply hk.not_ge
  apply hb.maximum hp' hp.1 hf hv
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he] with q hq hd
  exact hq (hi hd) (fun hC => hm (show q ∈ D ∩ C from ⟨hd,hC⟩))

theorem LeafBarrier.empty (h : LeafBarrier data s k C C)
    (hb : ExpansionBound data s k D) (hi : D ⊆ C) (hc : IsCompact D) :
    D = ∅ := by
  have he : D ∩ C = D := inter_eq_self_of_subset_left hi
  exact he.symm.trans (Set.disjoint_iff_inter_eq_empty.mp
    (h.excludes hb hi (by rwa [he])))

theorem leafBarrier_of_function (f : M → ℝ) (ht : ContinuousOn f C)
    (hi : ∀ p ∈ C, (𝓡∂ 3).IsInteriorPoint p)
    (hf : ∀ p ∈ C, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p)
    (hv : ∀ p ∈ C, mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hb : ∀ p ∈ C, k < data.levelMeanCurvature f p + s * data.levelTensorTrace f p)
    (he : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, q ∈ W → q ∉ C → f q ≤ f p) :
    LeafBarrier data s k W C := by
  refine ⟨f,ht,fun p hp => ⟨hi p hp.2,f,hf p hp.2,hv p hp.2,hb p hp.2,?_⟩⟩
  filter_upwards [he p hp.2] with q hq hw h
  exact (em (q ∈ C)).elim h (hq hw)

end JSPPenrose.FixedProfileJet.ExhaustionData
