import JSPPenrose.BrayHalfEquilibrium

/-! Datum testing the potential only on a high superlevel. -/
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

local instance BrayHalfHighDatumMeas : MeasurableSpace M := borel M
local instance BrayHalfHighDatumBorel : BorelSpace M := ⟨rfl⟩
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


theorem Equilibrium.high_datum [SigmaCompactSpace M] (hf : Equilibrium D W c q f)
    (he : EndOfHalf Ω c) (hq : 0 < q) (hW : closure W ⊆ Ω)
    (ht : t ∈ Ioo (0:ℝ) 1) : ∃ w, Datum W w ∧ ∀ x ∈ tsupport w, t < f x := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨s,hs,hs'⟩ := exists_between ht.2
  obtain ⟨K,hK,h⟩ := hf.limit he hq (sub_pos.mpr hs')
  obtain ⟨L,hL,hKL⟩ := exists_compact_superset hK
  have hsub : closure W \ interior L ⊆ interior {x | s < f x} := by
    rw [(isOpen_lt continuous_const hf.continuous).interior_eq]
    intro x hx
    exact (sub_lt_sub_iff_left _).mp (h x (subset_closure (hW hx.1))
      (fun he => hx.2 (hKL he)))
  obtain ⟨w,h₁,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    (isClosed_closure.sdiff isOpen_interior) hsub (n:=(⊤ : ℕ∞))
  have hhigh : ∀ x ∈ tsupport (w : M → ℝ), t < f x := by
    refine fun x hx => hs.trans_le (show s ≤ f x from
      closure_minimal ?_ (isClosed_le continuous_const hf.continuous) hx)
    intro y hy
    exact show s ≤ f y from le_of_not_gt fun hn => hy (h₀ y (fun ht => hn.not_ge (le_of_lt ht)))
  refine ⟨w,⟨w.property,?_,L,hL,?_⟩,hhigh⟩
  · intro x hx
    by_contra hn
    exact (ht.1.trans (hhigh x hx)).ne' (hf.zero x hn)
  exact fun x hx hn => h₁.self_of_nhdsSet x ⟨hx,fun ht => hn (interior_subset ht)⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

