import JSPPenrose.AMOuterBelt
import JSPPenrose.AMOuterShellFace

/-! Unforced equations and two-sided expansion bounds on a compact height strip. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {v : ℝ}
 {F : M → ℝ} {T : Set M}
    {ν m z L ε δ : ℝ} {n : ℕ}

open JSPPenrose.AMOuter.Chart

structure Unforced (data : SmoothInitialData M) (T : Set M) (f : M → ℝ) (ν m z : ℝ) : Prop where
  compact : IsCompact T
  free : T ⊆ (𝓡∂ 3).interior M
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f
  mass : 0 < m
  visc : 0 < ν
  visc5 : ν ≤ m ^ 5
  visc3 : ∀ p ∈ T, ν * data.jangWeight f p ^ 3 ≤ 1
  middle : ∀ p ∈ T, |f p - z| ≤ 4 → p ∈ interior T
  height : ∀ p ∈ T, |f p - z| ≤ 4 → |m * f p| ≤ 1
  equation : ∀ p ∈ T, |f p - z| ≤ 4 →
    data.regularizedJang data.secondFundamentalForm m f p + ν * data.laplacian f p = 0

structure Layer (data : SmoothInitialData M) (s k : ℝ) (I O D H : Set M) (f : M → ℝ)
    (ν m z L ε δ : ℝ) (n : ℕ) : Prop where
  solution : Unforced (data.affineSecondFundamental (-s) (k/2)) (band I O) f ν m z
  small : m ≤ δ
  high : ∀ p ∈ band I O, ν * data.jangWeight f p ^ n ≤ δ
  steep : Steep data f (band I O) L z
  near : ∀ v : ℝ, |v - z| ≤ 4 → |m * v - -4 * ε| ≤ ε
  slices : ∀ v : ℝ, |v - z| ≤ 4 → Slice I O D H f v
  bound : ∀ p ∈ band I O, |f p - z| ≤ 4 →
    k - 6*ε ≤ data.levelMeanCurvature f p + s * data.levelTensorTrace f p ∧
    data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ k - 2*ε

theorem Slice.middle (h : Slice I O D H f v) (hp : p ∈ band I O) (he : f p = v) :
    p ∈ interior (band I O) := by
  have hmem : p ∈ filled I O f v := .inr ⟨hp.1,he.le⟩
  have hi : p ∉ I := fun hn => (h.negative p ⟨hp,h.seed hn⟩).ne he
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [h.inner.isClosed.isOpen_compl.mem_nhds hi,
      isOpen_interior.mem_nhds (h.inc hmem)] with x hx hy
  exact ⟨interior_subset hy,fun h' => hx (interior_subset h')⟩

theorem Slice.region (h : Slice I O D H f v)
    (hl : ∀ p ∈ band I O, f p = v →
      data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ l) :
    filled I O f v ⊆ supportRegion data s l H :=
  (h.bound hl).subset_region h.compact.isClosed (h.inc.trans (interior_subset.trans h.fits))

theorem Layer.region (h : Layer data s k I O D H f ν m z L ε δ n) (hv : |v - z| ≤ 4) :
    filled I O f v ⊆ supportRegion data s (k-2*ε) H :=
  (h.slices v hv).region fun p hp he => (h.bound p hp (by rwa [he])).2

theorem Layer.cut (h : Layer data s k I O D H f ν m z L ε δ n) :
    Slice I O D H f z := h.slices z (by simp)

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
