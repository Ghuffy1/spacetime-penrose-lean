import JSPPenrose.BrayHalfSplit

/-! Green's identity when the differentiated factor is constant off a compact set
locally, with possibly different constants on the different ends. -/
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

local instance BrayHalfCompactGreenMeas : MeasurableSpace M := borel M
local instance BrayHalfCompactGreenBorel : BorelSpace M := ⟨rfl⟩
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


def FlatOutside (w : M → ℝ) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, ∃ a : ℝ, w =ᶠ[𝓝 x] fun _ => a

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Test.flat (hw : Test W w) : FlatOutside w :=
  ⟨tsupport w,hw.compact,fun _ hx => ⟨0,notMem_tsupport_iff_eventuallyEq.mp hx⟩⟩

omit [T2Space M] in
theorem laplacian_flat (D : SmoothInitialData M) (he : w =ᶠ[𝓝 p] fun _ => a) :
    D.laplacian w p = 0 := by
  rw [D.laplacian_eq_of_eventuallyEq he contMDiffAt_const,laplacian_const]
  rfl

omit [T2Space M] in
theorem laplacian_support (D : SmoothInitialData M) (w : M → ℝ) :
    tsupport (D.laplacian w) ⊆ tsupport w := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (laplacian_flat D (a:=0) (notMem_tsupport_iff_eventuallyEq.mp hn))

theorem FlatOutside.lap (hw : FlatOutside w)
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) (hi : tsupport w ⊆ W)
    (D : SmoothInitialData M) : Test W (D.laplacian w) := by
  refine ⟨fun _ => D.laplacian_smoothAt hs.contMDiffAt,(laplacian_support D w).trans hi,?_⟩
  obtain ⟨K,hK,h⟩ := hw
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  obtain ⟨a,he⟩ := h x hn
  exact hx (laplacian_flat D he)

theorem Test.lap (hw : Test W w) (D : SmoothInitialData M) : Test W (D.laplacian w) :=
  hw.flat.lap hw.smooth hw.inside D

theorem Datum.lap (hw : Datum W w) (ho : IsOpen W) (D : SmoothInitialData M) :
    Test W (D.laplacian w) :=
  FlatOutside.lap (hw.const ho) hw.smooth hw.inside D

theorem green_compact [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hk : HasCompactSupport f) :
    (∫ x, pairing D f w x ∂D.volume) = -∫ x, D.laplacian w x * f x ∂D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hL : Continuous (D.laplacian w) := continuous_iff_continuousAt.mpr
    fun x => (D.laplacian_smoothAt (hw.contMDiffAt (x:=x))).continuousAt
  have hI : Integrable (fun x => D.laplacian w x * f x) D.volume :=
    (hL.mul hf.continuous).integrable_of_hasCompactSupport hk.mul_left
  have he : pairing D f w = D.scalarGreenIntegrand w f - (fun x => D.laplacian w x * f x) := by
    ext x
    change _ = pairing D w f x + f x * D.laplacian w x - D.laplacian w x * f x
    rw [pairing_symm D f,mul_comm (f x),add_sub_cancel_right]
  rw [he,integral_sub' (green_integrable D hw hf hk) hI,green D hi hw hf hk,zero_sub]

theorem green_flat [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hk : FlatOutside w) :
    (∫ x, pairing D f w x ∂D.volume) = -∫ x, D.laplacian w x * f x ∂D.volume := by
  obtain ⟨K,hK,h⟩ := hk
  obtain ⟨η,hη,he⟩ := padding hK isOpen_univ (subset_univ _)
  let v (x : M) := η x * f x
  have heq (x) (hx : x ∈ K) : v =ᶠ[𝓝 x] f := by
    filter_upwards [he _ hx] with y hy
    simp [v,hy]
  have h₁ : pairing D f w = pairing D v w := by
    ext x
    by_cases hx : x ∈ K
    · rw [pairing,pairing,D.gradient_eq_of_eventuallyEq (heq x hx)]
    obtain ⟨a,ha⟩ := h x hx
    rw [pairing,pairing,mvfderiv_eq_of_eventuallyEq ha,mvfderiv_const]
    rfl
  have h₂ : (fun x => D.laplacian w x * f x) = fun x => D.laplacian w x * v x := by
    ext x
    by_cases hx : x ∈ K
    · rw [(heq x hx).eq_of_nhds]
    obtain ⟨a,ha⟩ := h x hx
    simp [laplacian_flat D ha]
  rw [h₁,h₂]
  exact green_compact D hi (hη.smooth.mul hf) hw hη.compact.mul_right

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

