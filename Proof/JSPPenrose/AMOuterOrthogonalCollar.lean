import JSPPenrose.AMOuterFlowLevel
import JSPPenrose.AMOuterFlowTube
import JSPPenrose.RegularLevelSurface
import JSPPenrose.CollarSliceNormal

/-! A compact regular level in a boundaryless spatial manifold has one smooth orthogonal collar with the given defining function as time. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter
open Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {V : SpatialVectorField M} {y : SpatialPoint} {p : M} {δ t r : ℝ}
    {f : M → ℝ} {D : SmoothInitialData M}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "ι₃" => 𝓡∂ 3
local notation "ι₂" => 𝓡 2
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)
open Orthogonal

theorem orthogonal_collar [T2Space M] [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (ι₃).IsInteriorPoint x)
    (hf : C∞ f) (hr : ∀ x, f x = 0 → δ₃ f x ≠ 0)
    (hc : IsCompact {x | f x = 0}) (hn : {x | f x = 0}.Nonempty) :
    ∃ C : ClosedSurface M, C.carrier = {x | f x = 0} ∧
      ∃ r > (0:ℝ), ∃ c : OpenPartialHomeomorph (ℝ × C.carrier) M,
        c.source = Ioo (-r) r ×ˢ univ ∧ {x | f x = 0} ⊆ c.target ∧
        ContMDiffOn (𝓘(ℝ,ℝ).prod ι₂) ι₃ ∞ c c.source ∧
        ContMDiffOn ι₃ (𝓘(ℝ,ℝ).prod ι₂) ∞ c.symm c.target ∧
        (∀ x : C.carrier, c (0,x) = x.val) ∧
        ∀ t ∈ Ioo (-r) r, ∀ x : C.carrier, f (c (t,x)) = t ∧
          HasMFDerivAt ι₁ ι₃ (fun s => c (s,x)) t
            ((1:ℝ →L[ℝ] ℝ).smulRight (normalizedGradient D f (c (t,x)))) := by
  let C := RegularLevelSurface.closedSurface f hf (fun x _ => hi x) hr hc
  have hC : C.carrier = {x | f x = 0} := rfl
  let : Nonempty C.carrier := (show C.carrier.Nonempty from hC.symm ▸ hn).to_subtype
  have hz (x : C.carrier) : f x.val = 0 := hC.subset x.property
  let normal := C.embedded.levelUnitNormal D f hf (fun x => hr _ (hz x)) 0 hz
  let speed := fun x : C.carrier => (D.tangentNorm x.val (D.gradient f x.val))⁻¹
  have hp (x) : speed x ≠ 0 := inv_ne_zero (D.gradient_norm_pos (hr _ (hz x))).ne'
  obtain ⟨V,h₀,R,hR,ha⟩ := Orthogonal.uniform D hi hf hr hc
  let family := fun z : ℝ × C.carrier => advance V (z.1,z.2.val)
  have hzero (x : C.carrier) : family (0,x) = C.embedded.map x := h₀ _
  have hs : ContMDiffOn (𝓘(ℝ,ℝ).prod ι₂) ι₃ ∞ family (Ioo (-R) R ×ˢ univ) := by
    have hj : ContMDiff (𝓘(ℝ,ℝ).prod ι₂) (𝓘(ℝ,ℝ).prod ι₃) ∞
        (fun z : ℝ × C.carrier => (z.1,z.2.val)) :=
      contMDiff_fst.prodMk (C.smoothEmbedding.contMDiff.comp contMDiff_snd)
    exact fun z hz' => ((ha _ (hz z.2) _ hz'.1).1.comp z (hj z)).contMDiffWithinAt
  have hv (x : C.carrier) : HasMFDerivAt ι₁ ι₃ (fun s => family (s,x)) 0
      ((1:ℝ →L[ℝ] ℝ).smulRight (speed x • normal.value x)) := by
    have ht := (ha _ (hz x) 0 ⟨neg_neg_of_pos hR,hR⟩).2.2
    change HasMFDerivAt ι₁ ι₃ (fun s => family (s,x)) 0
      ((1:ℝ →L[ℝ] ℝ).smulRight (normalizedGradient D f (advance V (0,x.val)))) at ht
    rw [h₀,normalizedGradient_value] at ht
    exact ht
  obtain ⟨r,hr,c,hc,hu,he,hd,hb⟩ := tube normal (fun _ => hi _) speed hp family R hR hs hzero hv
  refine ⟨C,hC,r,hr,c,hc,?_,hd,hb,?_,?_⟩
  · intro x hx
    let y : C.carrier := ⟨x,hC.symm.subset hx⟩
    have hy : ((0:ℝ),y) ∈ c.source := by rw [hc]; exact ⟨⟨neg_neg_of_pos hr,hr⟩,trivial⟩
    exact (show c (0,y) = x by rw [he,hzero]; rfl) ▸ c.map_source hy
  · intro x
    rw [he,hzero]
    rfl
  intro t ht x
  have ht' : t ∈ Ioo (-R) R := (hu (show (t,x) ∈ c.source by rw [hc]; exact ⟨ht,trivial⟩)).1
  rw [he]
  exact ⟨Valid.time hf (hz x) (h₀ _) hR (ha _ (hz x)) ht',(ha _ (hz x) _ ht').2.2⟩

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
