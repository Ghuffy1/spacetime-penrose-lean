import JSPPenrose.BrayHalfSplit
import JSPPenrose.BrayHalfPointCompare

/-! A single representative smooth on the open domain, continuous by the upper barrier. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfRepresentativeMeas : MeasurableSpace M := borel M
local instance BrayHalfRepresentativeBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


theorem WeakOn.congr (h : WeakOn D W u f) (he : EqOn f g W) : WeakOn D W u g := by
  intro w hw
  have heq : (fun x => w x * f x) = fun x => w x * g x := by
    ext x
    by_cases hx : x ∈ W
    · rw [he hx]
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport w from fun ht => hx (hw.inside ht))]
  rw [← heq]
  exact h w hw

theorem Minimizing.representative [SigmaCompactSpace M] (hu : Minimizing D W u)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ f : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f W ∧ WeakOn D W u f ∧
      ∀ x ∉ W, f x = 0 := by
  classical
  choose B hB h₁ h₂ g hg h₃ using fun x (hx : x ∈ W) => hu.patch hi hx
  let f (x : M) := if hx : x ∈ W then g x hx x else 0
  have hfg (x) (hx : x ∈ W) : EqOn f (g x hx) (B x hx) := by
    intro y hy
    have hy' := h₂ x hx hy
    rw [show f y = g y hy' y by simp [f,hy']]
    exact ((h₃ y hy').mono inter_subset_left).unique ((h₃ x hx).mono inter_subset_right)
      ((hB y hy').inter (hB x hx)) ((hg y hy').continuousOn.mono inter_subset_left)
      ((hg x hx).continuousOn.mono inter_subset_right) ⟨h₁ y hy',hy⟩
  have hs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f W := by
    intro x hx
    exact (((hg x hx).congr (hfg x hx)).contMDiffAt
      ((hB x hx).mem_nhds (h₁ x hx))).contMDiffWithinAt
  refine ⟨f,hs,WeakOn.glue hs.continuousOn
    (fun i => (hu.datum i).smooth.continuous.continuousOn) ?_,?_⟩
  · exact fun x hx => ⟨_,hB x hx,h₁ x hx,h₂ x hx,(h₃ x hx).congr (hfg x hx).symm⟩
  exact fun x hx => dite_eq_right hx

omit [T2Space M] in
theorem continuous_zero (ho : IsOpen W) (hf : ContinuousOn f W)
    (hz : ∀ x ∉ W, f x = 0) (hh : Upper D W h)
    (hb : ∀ x ∈ W, 0 ≤ f x ∧ f x ≤ -h x) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact hf.continuousAt (ho.mem_nhds hx)
  by_cases hc : x ∈ closure W
  · have hx' : x ∈ frontier W := ⟨hc,fun he => hx (interior_subset he)⟩
    have ht : Tendsto (fun y => |h y|) (𝓝 x) (𝓝 0) := by
      simpa [hh.boundary x hx'] using (hh.smooth.continuous.abs.continuousAt (x:=x)).tendsto
    rw [ContinuousAt,hz x hx]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · intro y
      by_cases hy : y ∈ W
      · exact (hb y hy).1
      exact (hz y hy).ge
    intro y
    by_cases hy : y ∈ W
    · exact (hb y hy).2.trans (neg_le_abs _)
    rw [hz y hy]
    exact abs_nonneg _
  apply (continuousAt_const (y:=(0:ℝ))).congr
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
  exact (hz _ (fun h => hy (subset_closure h))).symm

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

