import JSPPenrose.PastSeam
import JSPPenrose.LiftedNorm
import JSPPenrose.ScaledMatch

/-! The horizontal estimates in the coordinates of the compression strip. -/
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

def scaledForm (s : X) (v : SurfacePoint) := L.γ (j s) (mfderiv (𝓡 2) (𝓡 2) j s v)

theorem scaled_attached [IsManifold (𝓡 2) ∞ S] (hy : y.1 ∈ Icc (-(L.scaled D j hk hr ho).B) 0)
    (v : ℝ × SurfacePoint) :
    L.scaledForm j y.2 v.2 ≤ C ^ 2 * stripNorm D.doubled (L.scaled D j hk hr ho).e.symm y v ^ 2 := by
  have hh : y ∈ (L.scaled D j hk hr ho).e.target := (L.scaled D j hk hr ho).box ⟨⟨hy.1,hy.2.trans (L.scaled D j hk hr ho).right.le⟩,mem_univ _⟩
  have hx := L.scaled_range j hk (r:=r) (y:=y) ⟨hy.1,hy.2.trans (L.scaled D j hk hr ho).right.le⟩
  rw [L.scaled_norm D j hk hr ho hh]
  exact L.past_seam hr (x:=(stripScale j hk).symm y)
    ⟨hx.1,div_nonpos_of_nonpos_of_nonneg hy.2 hk.le⟩ (scaleVector j κ y v)

theorem scaled_original (hy : y.1 ∈ Ioc (0:ℝ) (L.scaled D j hk hr ho).d) (v : ℝ × SurfacePoint) :
    stripNorm data (D.port false ∘ (L.scaled D j hk hr ho).e.symm) y v ^ 2 ≤ v.1^2 + L.scaledForm j y.2 v.2 ∧
    v.1^2 + L.scaledForm j y.2 v.2 ≤ C ^ 2 * stripNorm D.doubled (L.scaled D j hk hr ho).e.symm y v ^ 2 := by
  have hy' : y.1 ∈ Icc (-(L.scaled D j hk hr ho).B) (L.scaled D j hk hr ho).d := ⟨(neg_nonpos.mpr (L.scaled D j hk hr ho).left.le).trans hy.1.le,hy.2⟩
  have hh : y ∈ (L.scaled D j hk hr ho).e.target := (L.scaled D j hk hr ho).box ⟨hy',mem_univ _⟩
  have hx := L.scaled_range j hk (r:=r) (y:=y) hy'
  have ho' := L.original ((stripScale j hk).symm y) ⟨div_pos hy.1 hk,hx.2⟩ (scaleVector j κ y v)
  have hs : κ^2 * (scaleVector j κ y v).1^2 = v.1^2 := by
    rw [← mul_pow]
    exact congrArg (fun t : ℝ => t^2) (mul_div_cancel₀ v.1 hk.ne')
  rw [L.scaled_norm D j hk hr ho hh,L.scaled_target_norm D j hk hr ho hh]
  rw [hs] at ho'
  exact ho'

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
