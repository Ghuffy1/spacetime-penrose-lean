import JSPPenrose.BrayHalfDistribution

/-! Capacitary potential on a smooth exterior, including its exact Dirichlet flux. -/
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

local instance BrayHalfEquilibriumMeas : MeasurableSpace M := borel M
local instance BrayHalfEquilibriumBorel : BorelSpace M := ⟨rfl⟩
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


structure Equilibrium (D : SmoothInitialData M) (W : Set M)
    (c : SmoothCoordinateChart M) (q : ℝ) (f : M → ℝ) : Prop where
  continuous : Continuous f
  zero : ∀ x ∉ W, f x = 0
  bounds : ∀ x, f x ∈ Icc (0:ℝ) 1
  smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f W
  harmonic : ∀ x ∈ W, D.laplacian f x = 0
  flux : ∀ w, Datum W w → -(∫ x, D.laplacian w x * f x ∂D.volume) = minimum D W
  tail : ∃ B > (0:ℝ), ∃ R : ℝ, ∀ x ∈ chartOuterTail c R, x ∈ W ∧
    1 - f x ≤ B * radial q (c.chart x)

theorem equilibrium [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hv : RegularDomain Ω W F) (he : EndOfHalf Ω c)
    (hne : ∃ f, Datum W f) (h₀ : 0 < q) (h₁ : q < 1)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1)) :
    ∃ f, Equilibrium D W c q f := by
  obtain ⟨u,g,h,hu,hL,hU,hb,B,hB,R,hR⟩ := minimizing D hi hv he hne h₀ h₁ hg
  obtain ⟨f,hs,hf,hz⟩ := hu.representative hi
  have hbound (x) (hx : x ∈ W) := hf.bounds hs.continuousOn hu hL hU hb hx
  refine ⟨f,continuous_zero hu.openSet hs.continuousOn hz hU
    (fun x hx => ⟨(hbound x hx).1.1,(hbound x hx).2.2⟩),hz,?_,hs,
    fun _ hx => hu.harmonic hi hf hs hx,fun _ hw => hu.flux hi hf hw,B,hB,R,?_⟩
  · intro x
    by_cases hx : x ∈ W
    · exact (hbound x hx).1
    exact (hz x hx).symm ▸ (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  intro x hx
  obtain ⟨hm,heq⟩ := hR x hx
  exact ⟨hm,heq ▸ sub_le_sub_left (hbound x hm).2.1 _⟩

theorem Equilibrium.limit (hf : Equilibrium D W c q f) (he : EndOfHalf Ω c)
    (hq : 0 < q) (hδ : 0 < δ) :
    ∃ K : Set M, IsCompact K ∧ ∀ x ∈ closure Ω, x ∉ K → 1 - f x < δ := by
  obtain ⟨B,_,R,hR⟩ := hf.tail
  have hl : Tendsto (fun r : ℝ => B * r^(-q)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hq).const_mul B
  obtain ⟨r,hr⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hδ))
  refine ⟨_,he.compact (max R r),?_⟩
  intro x hx hx'
  have ht : x ∈ chartOuterTail c (max R r) := by by_contra hn; exact hx' ⟨hx,hn⟩
  exact (hR x (tail_mono _ (le_max_left _ _) ht)).2.trans_lt
    (hr _ ((le_max_right _ _).trans ht.2.le))

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

