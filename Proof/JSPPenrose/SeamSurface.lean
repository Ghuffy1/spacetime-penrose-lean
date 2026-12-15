import JSPPenrose.LiftedSeam
import JSPPenrose.LabeledSeam

/-! The seam is a compact smooth embedded surface, with the original label manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {W : Set M} {q : M}


namespace SheetStrip
variable (D : MirrorCollar altered U) {z : D.Double}
variable [T2Space M] [CompactSpace S]

include L in
theorem seam_surface [IsManifold (𝓡 2) ∞ S] (h : ExteriorSide U F) :
    ∃ T : ClosedSurface D.Double, frontier (D.half false) = T.carrier ∧
      Nonempty (T.carrier ≃ₘ⟮𝓡 2,𝓡 2⟯ S) := by
  let a := L.lifted D
  let f := fun s : S => a.symm (-1,s)
  let g := fun z => (a z).2
  have ht (s : S) : ((-1:ℝ),s) ∈ a.target := L.lifted_attached D (by constructor <;> norm_num)
  have hf : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ f := fun s =>
    ((L.lifted_back D).contMDiffAt (a.open_target.mem_nhds (ht s))).comp s
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hg (s : S) : ContMDiffAt (𝓡∂ 3) (𝓡 2) ∞ g (f s) :=
    ((L.lifted_forward D).contMDiffAt (a.open_source.mem_nhds (a.map_target (ht s)))).snd
  have hinv : Function.LeftInverse g f := fun s => congrArg Prod.snd (a.right_inv (ht s))
  obtain ⟨T,he,hT⟩ := labeled_seam f g hf hg hinv D.all_inside
  refine ⟨T,?_,hT⟩
  rw [he]
  ext z
  rw [L.lifted_frontier D h]
  constructor
  · rintro ⟨hz,ht'⟩
    refine ⟨(a z).2,?_⟩
    have hx : ((-1:ℝ),(a z).2) = a z := Prod.ext ht'.symm rfl
    exact (congrArg a.symm hx).trans (a.left_inv hz)
  rintro ⟨s,rfl⟩
  exact ⟨a.map_target (ht s),congrArg Prod.fst (a.right_inv (ht s))⟩

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
