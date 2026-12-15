import JSPPenrose.BrayHalfCompactGreen
import JSPPenrose.BrayHalfRepresentative

/-! The minimizing representative is harmonic and its flux is the variational infimum. -/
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

local instance BrayHalfDistributionMeas : MeasurableSpace M := borel M
local instance BrayHalfDistributionBorel : BorelSpace M := ⟨rfl⟩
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


theorem extend_smooth [SigmaCompactSpace M] (ho : IsOpen W)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f W)
    (hk : IsCompact K) (h : K ⊆ W) :
    ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨η,hη,he⟩ := padding hk ho h
  refine ⟨fun x => η x * f x,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ W
    · exact hη.smooth.contMDiffAt.mul (hf.contMDiffAt (ho.mem_nhds hx))
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) x from
      contMDiffAt_const).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hη.inside ht))]
      with y hy
    simp [show η y = 0 from hy]
  filter_upwards [he _ hx] with y hy
  simp [hy]

theorem green_on [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (ho : IsOpen W)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f W) (hw : Test W w) :
    (∫ x, D.laplacian w x * f x ∂D.volume) = ∫ x, w x * D.laplacian f x ∂D.volume := by
  obtain ⟨g,hg,he⟩ := extend_smooth ho hf hw.compact hw.inside
  have h₁ : (fun x => D.laplacian w x * f x) = fun x => D.laplacian w x * g x := by
    ext x
    by_cases hx : x ∈ tsupport w
    · rw [(he _ hx).eq_of_nhds]
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (laplacian_support D w h))]
  have h₂ : (fun x => w x * D.laplacian f x) = fun x => D.laplacian g x * w x := by
    ext x
    by_cases hx : x ∈ tsupport w
    · rw [D.laplacian_eq_of_eventuallyEq (he _ hx)
        ((hf.contMDiffAt (ho.mem_nhds (hw.inside hx))).of_le (by simp)),mul_comm]
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h₁,h₂]
  apply neg_injective
  rw [← green_flat D hi hg hw.smooth hw.flat,← green_compact D hi hw.smooth hg hw.compact]
  exact integral_congr_ae (Eventually.of_forall (pairing_symm D g w))

theorem Minimizing.dual [SigmaCompactSpace M] (hu : Minimizing D W u)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hf : WeakOn D W u f)
    (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) (hs : tsupport w ⊆ W) (hk : FlatOutside w)
    (hl : Tendsto (fun i => ∫ x, pairing D (u i) w x ∂D.volume) atTop (𝓝 a)) :
    -(∫ x, D.laplacian w x * f x ∂D.volume) = a := by
  have he (i) := green_flat D hi (hu.datum i).smooth hw hk
  simp_rw [he] at hl
  exact tendsto_nhds_unique (hf _ (hk.lap hw hs D)).neg (hl.mono_left seqLim_le)

theorem Minimizing.flux [SigmaCompactSpace M] (hu : Minimizing D W u)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hf : WeakOn D W u f)
    (hw : Datum W w) :
    -(∫ x, D.laplacian w x * f x ∂D.volume) = minimum D W :=
  hu.dual hi hf hw.smooth hw.inside (hw.const hu.openSet) (hu.cross hw)

theorem Minimizing.harmonic [SigmaCompactSpace M] (hu : Minimizing D W u)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hf : WeakOn D W u f)
    (hs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f W) (hp : p ∈ W) :
    D.laplacian f p = 0 := by
  have hc : ContinuousOn (D.laplacian f) W := fun x hx =>
    (D.laplacian_smoothAt (hs.contMDiffAt (hu.openSet.mem_nhds hx))).continuousAt.continuousWithinAt
  refine detect_eq D hu.openSet hc (continuousOn_const (c:=(0:ℝ))) ?_ hp
  intro w hw
  have he := hu.dual hi hf hw.smooth hw.inside hw.flat (hu.euler hw)
  rw [← green_on D hi hu.openSet hs hw]
  simpa using neg_eq_zero.mp he

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

