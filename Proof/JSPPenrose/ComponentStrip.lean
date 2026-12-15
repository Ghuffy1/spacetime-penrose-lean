import JSPPenrose.StripLabelRestriction
import JSPPenrose.ComponentLabels

/-! The chosen open component carries the restriction of the normalized strip. -/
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

variable (h : SheetComponent U W)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SurfacePoint X]
    (a : SurfaceLabel X S) {y : ℝ × X}

namespace SheetStrip

def component (h : SheetComponent U W) (ha : a.j.target = L.atZero ⁻¹' W) :
    SheetStrip data altered W F V C κ X := by
  let γ := fun z v => L.γ (a.j z) (mfderiv (𝓡 2) (𝓡 2) a.j z v)
  have hd := L.positive
  refine ⟨L.part a,L.d/2,γ,half_pos hd,fun _ hx => L.part_box a hx.1,
    fun _ hp => L.location hp.1.1,fun _ hp => L.inside hp.1.1,L.part_forward a,
    L.part_backward a,?_,fun _ hp => L.trapped _ hp.1.1,?_,
    fun _ hp => L.part_agreement a hp,?_,?_⟩
  · intro p hp
    obtain ⟨he,hz,ht⟩ := (L.part_source a).mp hp
    constructor
    · exact fun hw => (L.region _ he).mp (h.subset hw)
    intro ht'
    have hy : (L.e p).1 ∈ Ioc (-1:ℝ) L.d := ⟨ht',ht.2.le⟩
    have hh := (L.fibre hy h).mpr (ha.subset hz)
    rwa [L.e.left_inv he] at hh
  · rintro p ⟨hw,hf⟩
    have hu := h.subset hw
    have hx := L.cover ⟨hu,hf⟩
    have hl := (L.region _ hx).mp hu
    have ht := (L.trapped _ hx).mp hf
    apply (L.part_source a).mpr
    have hy : (L.e p).1 ∈ Ioc (-1:ℝ) L.d := ⟨hl,ht.trans hd.le⟩
    exact ⟨hx,ha.symm.subset ((L.fibre hy h).mp (by rw [L.e.left_inv hx]; exact hw)),
      by linarith,ht.trans_lt hd⟩
  · intro y hy v
    have hh : y.1 ∈ Icc (-1-L.d) L.d := ⟨(sub_le_self _ hd.le).trans hy.1,hy.2.trans hd.le⟩
    rw [L.part_norm a altered hh v]
    exact L.attached _ hy _
  intro y hy v
  have hh : y.1 ∈ Icc (-1-L.d) L.d :=
    ⟨by linarith only [hy.1,hd],by linarith only [hy.2,hd]⟩
  rw [L.part_norm a data hh v,L.part_norm a altered hh v]
  exact L.original _ ⟨hy.1,hh.2⟩ _

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
