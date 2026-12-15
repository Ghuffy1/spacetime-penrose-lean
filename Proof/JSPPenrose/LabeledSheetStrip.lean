import JSPPenrose.StripLabelProduct
import JSPPenrose.StripPiece

/-! Extend a strip to an open set of labels without changing its intrinsic length estimates. -/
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

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace SurfacePoint Y]
    [TopologicalSpace X] [ChartedSpace SurfacePoint X]

variable (a : SurfaceLabel S X)

def SheetStrip.relabel : StripPiece data altered U F V C κ X a.j.target := by
  let γ := fun (z : X) (v : SurfacePoint) =>
    L.γ (a.j.symm z) (mfderiv (𝓡 2) (𝓡 2) a.j.symm z v)
  let e := L.e.trans a.product
  have hnorm (x : ℝ × X) (hx : x.2 ∈ a.j.target)
      (hx' : (x.1,a.j.symm x.2) ∈ L.e.target) (Z : SmoothInitialData M) (v : ℝ × SurfacePoint) :
      stripNorm Z e.symm x v =
        stripNorm Z L.e.symm (x.1,a.j.symm x.2) (v.1,mfderiv (𝓡 2) (𝓡 2) a.j.symm x.2 v.2) :=
    label_strip_norm (j:=a.j.symm) (f:=L.e.symm) Z
      ((a.backward.contMDiffAt (a.j.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
      ((L.backward.contMDiffAt (L.e.open_target.mem_nhds hx')).mdifferentiableAt (by simp)) v
  refine ⟨e,L.d,γ,L.positive,fun _ hx => hx.1.2,?_,fun _ hp => L.location hp.1,
    fun _ hp => L.inside hp.1,?_,?_,fun _ hp => L.region _ hp.1,
    fun _ hp => L.trapped _ hp.1,fun _ hp => ⟨L.cover hp,a.prod_src _⟩,?_,?_,?_⟩
  · exact fun x hx => ⟨a.prod_tgt hx.2,L.box ⟨hx.1,mem_univ _⟩⟩
  · exact a.prod_forward.comp_contMDiffOn (L.forward.mono (fun _ hp => hp.1))
  · exact L.backward.comp (a.prod_backward.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  · intro p hp ht
    dsimp only [e]
    rw [a.lift_turn]
    exact L.agreement p hp.1 ht
  · intro x hz hx v
    have hi := L.attached_box (x:=(x.1,a.j.symm x.2)) hx
    rw [hnorm x hz hi altered v]
    exact L.attached _ hx _
  intro x hz hx v
  have hi := L.outer_box (x:=(x.1,a.j.symm x.2)) hx
  rw [hnorm x hz hi data v,hnorm x hz hi altered v]
  exact L.original _ hx _

end JSPPenrose.FixedProfileJet.ExhaustionData
