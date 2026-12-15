import JSPPenrose.StripRescaling

/-! The collar strip extends past the seam inside the reflection neighborhood. -/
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

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SurfacePoint X]
    (j : X ≃ₘ⟮𝓡 2,𝓡 2⟯ S) (hk : 0 < κ) {y : ℝ × X}
    (hr : L.RoomSize r) (ho : L.room r ⊆ D.O)

include hr ho in
theorem extended_box (hx : x.1 ∈ Icc (-1-r/2) L.d) : x ∈ (L.lifted D).target := by
  have ht : x ∈ L.e.target := L.box
    ⟨⟨by linarith only [hx.1,hr.positive,hr.width],hx.2⟩,mem_univ _⟩
  refine ⟨ht,?_⟩
  by_cases hl : -1 < x.1
  · exact Or.inl ((L.region _ (L.e.map_target ht)).mpr (by rw [L.e.right_inv ht]; exact hl))
  apply Or.inr
  apply ho
  refine ⟨L.e.map_target ht,?_⟩
  rw [L.e.right_inv ht]
  constructor <;> linarith only [hl,hx.1,hr.positive]

include hk in
theorem scaled_range (hy : y.1 ∈ Icc (-(κ*(1+r/2))) (κ*L.d)) :
    ((stripScale j hk).symm y).1 ∈ Icc (-1-r/2) L.d := by
  change y.1/κ ∈ Icc (-1-r/2) L.d
  exact ⟨(le_div_iff₀ hk).mpr (by linarith only [hy.1]),
    (div_le_iff₀ hk).mpr (by linarith only [hy.2])⟩

def scaled (hr : L.RoomSize r) (ho : L.room r ⊆ D.O) :
    CollarStrip (D.half false) X := by
  let a := (L.lifted D).trans (stripScale j hk).toOpenPartialHomeomorph
  refine ⟨a,κ*(1+r/2),κ*L.d,mul_pos hk (by linarith only [hr.positive]),
    mul_pos hk L.positive,?_,?_⟩
  · intro y hy
    exact ⟨mem_univ _,L.extended_box D hr ho (L.scaled_range j hk hy.1)⟩
  intro z hz he
  have hh := (L.lifted_closure D he.1).mp hz
  change -(κ*(1+r/2)) < κ * (L.lifted D z).1
  rw [← mul_neg]
  exact mul_lt_mul_of_pos_left (by linarith only [hh,hr.positive]) hk

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
