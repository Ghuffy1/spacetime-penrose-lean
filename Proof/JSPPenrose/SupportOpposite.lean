import JSPPenrose.SupportCollarMaximum

/-! Changing the defining function to its negative gives the negative expansion for the opposite choice of sign. -/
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

theorem reverse_level (data : SmoothInitialData M) (s : ℝ)
    (hi : (𝓡∂ 3).IsInteriorPoint p) (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p) :
    data.levelMeanCurvature (-f) p + s * data.levelTensorTrace (-f) p =
      -(data.levelMeanCurvature f p + (-s) * data.levelTensorTrace f p) := by
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have hy := c.chart.map_source hc
  have h' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (c.chart.symm (c.chart p)) := by rwa [c.chart.left_inv hc]
  have he := chartExpansion_intrinsic data (-s) hy h'
  have he' := chartExpansion_intrinsic data s hy (f:=-f) h'.neg
  rw [c.chart.left_inv hc] at he he'
  rw [← he,← he']
  let K := c.tensorInCoordinates data
  let g := c.metricInCoordinates data
  let y := c.chart p
  let φ := f ∘ c.chart.symm
  change levelTest g K s (fun z => -φ z) y = -levelTest g K (-s) φ y
  rw [levelTest_reverse (A:=g) (L:=-K) EventuallyEq.rfl (by simp)]
  simp only [levelTest,Pi.neg_apply,smul_neg,neg_smul]

variable {W C : Set M}

theorem opposite_leaf_barrier
    (r : M → ℝ) (hr : ContinuousOn r C)
    (ht : ∀ p ∈ W ∩ C, (𝓡∂ 3).IsInteriorPoint p ∧
      ∃ f : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p ∧ mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧
        data.levelMeanCurvature f p + (-s) * data.levelTensorTrace f p < -k ∧
          ∀ᶠ q in 𝓝 p, q ∈ W → (q ∈ C → r p ≤ r q) → f p ≤ f q) :
    LeafBarrier data s k W C := by
  refine ⟨-r,hr.neg,?_⟩
  intro p hp
  obtain ⟨hi,f,hf,hv,hk,he⟩ := ht p hp
  refine ⟨hi,-f,hf.neg,by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hv,?_,?_⟩
  · rw [reverse_level data s hi hf]
    linarith only [hk]
  · filter_upwards [he] with q hq hw hh
    exact neg_le_neg (hq hw fun h => neg_le_neg_iff.mp (hh h))

end JSPPenrose.FixedProfileJet.ExhaustionData
