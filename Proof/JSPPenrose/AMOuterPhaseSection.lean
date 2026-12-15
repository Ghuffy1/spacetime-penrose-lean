import JSPPenrose.AMOuterExposeFactor
import JSPPenrose.AMOuterPhaseCut
import JSPPenrose.CutSection

/-! Gluing the free interface to retained components of the physical boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {E S : Set X} {x : X} {f g : X → ℝ}

theorem exterior_side (hp : ∀ p, f p ≤ 0 ↔ p ∈ phase d E ∪ (𝓡∂ 3).boundary X)
    (hq : ∀ p, 0 ≤ f p ↔ p ∈ phase d Eᶜ) (hm : MeasurableSet E)
    (hs : Disjoint ((𝓡∂ 3).boundary X) (surface d E)) : Side f := by
  constructor
  · exact fun p ht => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      fun hb => ht.not_ge ((hp p.val).mpr (.inr hb))
  intro p hi
  have hz : p.val ∉ phase d E := fun h => disjoint_left.mp hs
    (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mpr hi) ⟨h,(hq _).mp p.property⟩
  filter_upwards [(phase_closed d E).isOpen_compl.mem_nhds hz] with y hy
  refine ⟨(hq y).mpr ((phase_or d hm y).resolve_left hy),?_⟩
  rw [← not_le,hp y,mem_union,or_iff_right hy]
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).symm

theorem phase_section (e : AsymptoticEnd X) (hm : Optimal d E)
    (hs : Disjoint ((𝓡∂ 3).boundary X) (surface d E))
    (hc : IsCompact (phase d E)) :
    ∃ P : Section X, (∀ p, P.f p ≤ 0 ↔ p ∈ phase d E ∪ (𝓡∂ 3).boundary X) ∧
      ∀ p, 0 ≤ P.f p ↔ p ∈ phase d Eᶜ := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hi : surface d E ⊆ (𝓡∂ 3).interior X :=
    fun _ hp => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      fun hb => disjoint_left.mp hs hb hp
  obtain ⟨f,hf,ht,hv⟩ := phase_cut hm hi hc
  obtain ⟨g,hg,hn,hz,hr⟩ := expose_factor e hm.1 hs
  have ha (p) : (f*g) p ≤ 0 ↔ p ∈ phase d E ∪ (𝓡∂ 3).boundary X := by
    by_cases he : g p = 0
    · exact iff_of_true (by simp [he]) (.inr ((hz p).mp he).1)
    have hu (h : p ∈ (𝓡∂ 3).boundary X) : p ∈ phase d E :=
      (phase_or d hm.1 p).resolve_right fun h' => he ((hz p).mpr ⟨h,h'⟩)
    rw [Pi.mul_apply,← zero_mul (g p),mul_le_mul_iff_left₀ ((hn p).lt_of_ne (Ne.symm he)),ht,mem_union]
    exact ⟨Or.inl,Or.rec id hu⟩
  have hb (p) : 0 ≤ (f*g) p ↔ p ∈ phase d Eᶜ := by
    by_cases he : g p = 0
    · exact iff_of_true (by simp [he]) ((hz p).mp he).2
    rw [Pi.mul_apply,mul_nonneg_iff_of_pos_right ((hn p).lt_of_ne (Ne.symm he)),hv]
  have hreg (p) (h : (f*g) p = 0) : mvfderiv (I:=𝓡∂ 3) (f*g) p ≠ 0 := by
    rw [mvfderiv_mul ((hf.smooth p).mdifferentiableAt (by simp)) ((hg p).mdifferentiableAt (by simp))]
    have hd : f p = 0 → g p ≠ 0 := fun h' h'' =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hf.interior p h') ((hz p).mp h'').1
    rcases mul_eq_zero.mp h with h'|h'
    · simp only [h',zero_smul,zero_add,add_zero]
      exact smul_ne_zero (hd h') (hf.regular p h')
    simp only [h',zero_smul,zero_add,add_zero]
    exact smul_ne_zero (fun h'' => hd h'' h') (hr p h')
  refine ⟨⟨f*g,hf.smooth.mul hg,exterior_side ha hb hm.1 hs,hreg,?_⟩,ha,hb⟩
  have he : {p | (f*g) p ≤ 0} = phase d E ∪ (𝓡∂ 3).boundary X := Set.ext ha
  rw [he]
  exact hc.union d.compact_boundary

end Robinson.Cuts
end JSPPenrose.FixedProfileJet.ExhaustionData
