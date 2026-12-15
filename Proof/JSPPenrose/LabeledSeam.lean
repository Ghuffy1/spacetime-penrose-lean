import JSPPenrose.SurfaceChartDiffeomorph
import JSPPenrose.InteriorSmoothEmbedding
import JSPPenrose.ClosedSurface

/-! The image of a compact parametrized surface with a smooth recovery map is a closed surface carrying the original labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable [IsManifold (𝓡 2) ∞ S] [T2Space M] [CompactSpace S]

theorem labeled_seam (f : S → M) (g : M → S) (hf : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ f)
    (hg : ∀ s, ContMDiffAt (𝓡∂ 3) (𝓡 2) ∞ g (f s)) (hgf : Function.LeftInverse g f)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ T : ClosedSurface M, T.carrier = range f ∧ Nonempty (T.carrier ≃ₘ⟮𝓡 2,𝓡 2⟯ S) := by
  have hd (s : S) : Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) f s) := by
    have he := mfderiv_comp s ((hg s).mdifferentiableAt (by simp))
      (hf.mdifferentiable (by simp) s)
    rw [hgf.id,mfderiv_id] at he
    intro v w hvw
    have hv := DFunLike.congr_fun he v
    have hw := DFunLike.congr_fun he w
    exact hv.trans ((congrArg (mfderiv (𝓡∂ 3) (𝓡 2) g (f s)) hvw).trans hw.symm)
  let i := Equiv.ofInjective f hgf.injective
  have hc : Continuous i := hf.continuous.subtype_mk (fun s => mem_range_self s)
  let j := i.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  let a := j.symm
  let := SurfaceChartTransport.chartedSpace a
  let := SurfaceChartTransport.isManifold a
  let b := SurfaceChartTransport.diffeomorph a
  have heq : f ∘ a = (Subtype.val : range f → M) :=
    funext fun p => congrArg Subtype.val (j.apply_symm_apply p)
  have hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : range f → M) :=
    heq ▸ (show ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (f ∘ a) from hf.comp b.contMDiff)
  have hinj (p : range f) : Function.Injective
      (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : range f → M) p) := by
    rw [← heq,mfderiv_comp p (hf.mdifferentiable (by simp) (a p))
      (b.mdifferentiable (by simp) p)]
    exact (hd (a p)).comp (b.isInvertible_mfderiv (by simp)).injective
  have hem := isSmoothEmbedding_of_interior _ hs Topology.IsEmbedding.subtypeVal hinj
    (fun p => hi p.val)
  exact ⟨{carrier := range f, smoothEmbedding := hem, isCompact := isCompact_range hf.continuous},
    rfl,⟨b⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
