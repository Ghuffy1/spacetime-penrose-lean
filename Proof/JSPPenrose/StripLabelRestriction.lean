import JSPPenrose.OpenSurfaceLabel
import JSPPenrose.StripExtension

/-! Restriction in time and in the open manifold of surface labels. -/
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



variable {X : Type*} [TopologicalSpace X] [ChartedSpace SurfacePoint X]
    (a : SurfaceLabel X S) {y : ℝ × X}

namespace SheetStrip

def part : OpenPartialHomeomorph M (ℝ × X) :=
  ((L.e.trans a.product.symm).symm.restrOpen (Ioo (-1-L.d) L.d ×ˢ (univ : Set X))
    (isOpen_Ioo.prod isOpen_univ)).symm

theorem part_source : p ∈ (L.part a).source ↔
    p ∈ L.e.source ∧ (L.e p).2 ∈ a.j.target ∧ (L.e p).1 ∈ Ioo (-1-L.d) L.d :=
  ⟨fun h => ⟨h.1.1,h.1.2.2,h.2.1⟩,
    fun h => ⟨⟨h.1,a.prod_tgt h.2.1⟩,h.2.2,mem_univ _⟩⟩

theorem part_box (hy : y.1 ∈ Icc (-1-L.d/2) (L.d/2)) : y ∈ (L.part a).target := by
  have ht := L.positive
  have hx : y.1 ∈ Ioo (-1-L.d) L.d := ⟨by linarith only [hy.1,ht],by linarith only [hy.2,ht]⟩
  exact ⟨⟨a.prod_src y,L.box ⟨⟨hx.1.le,hx.2.le⟩,mem_univ _⟩⟩,hx,mem_univ _⟩

theorem part_forward : ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ (L.part a) (L.part a).source :=
  a.prod_backward.comp (L.forward.mono (fun _ hp => hp.1.1)) (fun _ hp => hp.1.2)

theorem part_backward : ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ (L.part a).symm (L.part a).target :=
  L.backward.comp a.prod_forward.contMDiffOn (fun _ hy => hy.1.2)

theorem part_agreement (hp : p ∈ (L.part a).source) (ht : (L.part a p).1 = -1) :
    ∀ᶠ q in 𝓝 p, FlipAgreement altered (stripTurn (L.part a)) q := by
  have hg : stripTurn (L.part a) =ᶠ[𝓝 p] stripTurn L.e := by
    filter_upwards [(L.part a).open_source.eventually_mem hp] with q hq
    have hi := (L.part_source a).mp hq
    change L.e.symm (-2-(L.e q).1,a.j (a.j.symm (L.e q).2)) = _
    rw [a.j.right_inv hi.2.1]
    rfl
  filter_upwards [L.agreement _ hp.1.1 ht,eventually_eventually_nhds.mpr hg] with q ha hq
  exact ha.germ hq

theorem part_norm (Z : SmoothInitialData M) (hy : y.1 ∈ Icc (-1-L.d) L.d)
    (v : ℝ × SurfacePoint) : stripNorm Z (L.part a).symm y v =
      stripNorm Z L.e.symm (y.1,a.j y.2) (v.1,mfderiv (𝓡 2) (𝓡 2) a.j y.2 v.2) :=
  label_strip_norm (j:=a.j) (f:=L.e.symm) Z (a.forward.mdifferentiableAt (by simp))
    ((L.backward.contMDiffAt (L.e.open_target.mem_nhds (L.box ⟨hy,mem_univ _⟩))).mdifferentiableAt
      (by simp)) v

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
