import JSPPenrose.SheetComponent

/-! Vertical segments select exactly a clopen set of labels for the chosen component. -/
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

namespace SheetStrip

def atZero (z : S) := L.e.symm (0,z)

theorem zero_target (z : S) : (0,z) ∈ L.e.target :=
  L.attached_box (by constructor <;> norm_num)

theorem zero_continuous : Continuous L.atZero :=
  L.e.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_id) L.zero_target

theorem zero_region (z : S) : L.atZero z ∈ U := by
  have hx := L.zero_target z
  exact (L.region _ (L.e.map_target hx)).mpr (by rw [L.e.right_inv hx]; norm_num)

theorem fibre (hx : x.1 ∈ Ioc (-1:ℝ) L.d) (h : SheetComponent U W) :
    L.e.symm x ∈ W ↔ L.atZero x.2 ∈ W := by
  let g : ℝ → M := fun t => L.e.symm (t,x.2)
  have hg (t : ℝ) (ht : t ∈ Ioc (-1:ℝ) L.d) : (t,x.2) ∈ L.e.target :=
    L.box ⟨⟨(sub_le_self _ L.positive.le).trans ht.1.le,ht.2⟩,mem_univ _⟩
  have hg' : ContinuousOn g (Ioc (-1:ℝ) L.d) :=
    L.e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn hg
  have hi : g '' Ioc (-1:ℝ) L.d ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    apply (L.region _ (L.e.map_target (hg _ ht))).mpr
    rw [L.e.right_inv (hg _ ht)]
    exact ht.1
  apply h.along (isPreconnected_Ioc.image g hg') hi
  · exact ⟨x.1,hx,rfl⟩
  exact ⟨0,⟨by norm_num,L.positive.le⟩,rfl⟩

theorem open_labels (h : SheetComponent U W) : IsOpen (L.atZero ⁻¹' W) :=
  h.open_side.preimage L.zero_continuous

theorem closed_labels (h : SheetComponent U W) : IsClosed (L.atZero ⁻¹' W) := by
  have he : L.atZero ⁻¹' W = L.atZero ⁻¹' closure W := by
    ext z
    exact ⟨fun hz => subset_closure hz,fun hz => h.relative hz (L.zero_region z)⟩
  rw [he]
  exact isClosed_closure.preimage L.zero_continuous

theorem labels_nonempty (h : SheetComponent U W) (ha : (W ∩ F).Nonempty) :
    (L.atZero ⁻¹' W).Nonempty := by
  obtain ⟨p,hp,hf⟩ := ha
  have hu := h.subset hp
  have hx := L.cover ⟨hu,hf⟩
  have ht : (L.e p).1 ∈ Ioc (-1:ℝ) L.d :=
    ⟨(L.region _ hx).mp hu,((L.trapped _ hx).mp hf).trans L.positive.le⟩
  exact ⟨_,(L.fibre ht h).mp (by rw [L.e.left_inv hx]; exact hp)⟩

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
