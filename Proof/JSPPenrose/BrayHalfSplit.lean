import JSPPenrose.BrayHalfDetect

/-! Locality of distributional convergence via a compact smooth test decomposition. -/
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

local instance BrayHalfSplitMeas : MeasurableSpace M := borel M
local instance BrayHalfSplitBorel : BorelSpace M := ⟨rfl⟩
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


theorem padding [SigmaCompactSpace M] (hK : IsCompact K) (ho : IsOpen W) (h : K ⊆ W) :
    ∃ η : M → ℝ, Test W η ∧ ∀ x ∈ K, η =ᶠ[𝓝 x] fun _ => 1 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨L,hL,hKL,hLW⟩ := exists_compact_between hK ho h
  obtain ⟨η,he,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    hK.isClosed hKL (n := (⊤ : ℕ∞))
  have hi : tsupport (η : M → ℝ) ⊆ L :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hz x hn)) hL.isClosed
  exact ⟨η,⟨η.property,hi.trans hLW,hL.of_isClosed_subset (isClosed_tsupport _) hi⟩,
    fun _ hx => he.filter_mono (nhds_le_nhdsSet hx)⟩

theorem Test.split [SigmaCompactSpace M] (hw : Test (W ∪ A) w)
    (ho : IsOpen W) (ha : IsOpen A) :
    ∃ g h, Test W g ∧ Test A h ∧ ∀ x, w x = g x + h x := by
  have hk : IsCompact (tsupport w \ A) := hw.compact.inter_right ha.isClosed_compl
  obtain ⟨η,hη,he⟩ := padding hk ho (fun x hx => (hw.inside hx.1).resolve_right hx.2)
  refine ⟨fun x => w x * η x,fun x => w x * (1 - η x),
    ⟨hw.smooth.mul hη.smooth,?_,hw.compact.mul_right⟩,
    ⟨hw.smooth.mul (contMDiff_const.sub hη.smooth),?_,hw.compact.mul_right⟩,
    fun x => by ring⟩
  · intro x hx
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun ht => hn (hη.inside ht))]
      with y hy
    simp [show η y = 0 from hy]
  intro x hx
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  by_cases hs : x ∈ tsupport w
  · filter_upwards [he x ⟨hs,hn⟩] with y hy
    simp [hy]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
  simp [show w y = 0 from hy]

theorem WeakOn.union [SigmaCompactSpace M] (hf : WeakOn D W u f) (hg : WeakOn D A u f)
    (ho : IsOpen W) (ha : IsOpen A) (hcf : ContinuousOn f (W ∪ A))
    (hcu : ∀ i, ContinuousOn (u i) (W ∪ A)) : WeakOn D (W ∪ A) u f := by
  intro w hw
  obtain ⟨g,h,ht,ht',he⟩ := hw.split ho ha
  have heq {v : M → ℝ} (hv : ContinuousOn v (W ∪ A)) :
      (∫ x, w x * v x ∂D.volume) = (∫ x, g x * v x ∂D.volume) +
        ∫ x, h x * v x ∂D.volume := by
    simp_rw [he,add_mul]
    exact integral_add (ht.mul_int D ho (hv.mono subset_union_left))
      (ht'.mul_int D ha (hv.mono subset_union_right))
  simp_rw [heq hcf,fun i => heq (hcu i)]
  exact (hf g ht).add (hg h ht')

theorem WeakOn.glue [SigmaCompactSpace M] (hcf : ContinuousOn f W)
    (hcu : ∀ i, ContinuousOn (u i) W)
    (h : ∀ x ∈ W, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ WeakOn D B u f) :
    WeakOn D W u f := by
  intro w hw
  let P : Set M → Prop := fun K => ∃ B, IsOpen B ∧ K ⊆ B ∧ B ⊆ W ∧ WeakOn D B u f
  have hp : P (tsupport w) := by
    refine IsCompact.induction_on (show IsCompact (tsupport w) from hw.compact) ?_ ?_ ?_ ?_
    · refine ⟨∅,isOpen_empty,empty_subset _,empty_subset _,?_⟩
      intro g hg
      have hz (x) : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hg.inside h)
      simp [hz]
    · rintro s t hst ⟨B,hB,h₁,h₂,h₃⟩
      exact ⟨B,hB,hst.trans h₁,h₂,h₃⟩
    · rintro s t ⟨B,hB,h₁,h₂,h₃⟩ ⟨C,hC,k₁,k₂,k₃⟩
      have hs := union_subset h₂ k₂
      exact ⟨B ∪ C,hB.union hC,union_subset_union h₁ k₁,hs,
        h₃.union k₃ hB hC (hcf.mono hs) (fun i => (hcu i).mono hs)⟩
    intro x hx
    obtain ⟨B,hB,hxB,hB₁,hB₂⟩ := h x (hw.inside hx)
    exact ⟨B,mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hxB),B,hB,Subset.rfl,hB₁,hB₂⟩
  obtain ⟨B,_,h₁,_,h₃⟩ := hp
  exact h₃ w ⟨hw.smooth,h₁,hw.compact⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

