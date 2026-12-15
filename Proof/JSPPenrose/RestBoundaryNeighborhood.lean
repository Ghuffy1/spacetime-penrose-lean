import JSPPenrose.RestBoundaryParts
import JSPPenrose.ScalarMinimum

/-! A strict signed neighborhood around the assigned faces with the defining function bounded away from zero on its rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {m : ℝ} [T2Space M]

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
  {σ : HorizonSign} {a : ℝ} {U A H K : Set M}

omit [T2Space M] in
theorem BoundaryHeight.zeros (h : BoundaryHeight data f)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hz : f p = 0) : p ∈ (𝓡∂ 3).boundary M := by
  by_contra hp
  have hi : (𝓡∂ 3).IsInteriorPoint p := by
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr hp
  have hm : IsLocalMin f p := Eventually.of_forall fun z => by
    change f p ≤ f z
    rw [hz]
    exact h.nonneg _
  exact hv (SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum f
    ((h.smooth p).mdifferentiableAt (by simp)) hi hm)

theorem BoundaryHeight.neighborhood (h : BoundaryHeight data f)
    (hl : ∀ p ∈ assigned σ B, lev data σ f p < -a)
    (hu : IsOpen U) (hb : assigned σ B ⊆ U) :
    ∃ L : Set M, ∃ t > (0:ℝ), IsCompact L ∧ L ⊆ U ∧ assigned σ B ⊆ interior L ∧
      (∀ p ∈ L, mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧ lev data σ f p < -a) ∧
      ∀ p ∈ L, f p ≤ t → p ∈ interior L := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let V := {p : M | mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧ lev data σ f p < -a}
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hc : ContinuousAt (lev data σ f) p :=
      (data.levelExpansion_smoothAt f h.smooth σ hp.1).continuousAt
    exact (regular_near data h.smooth hp.1).and (hc.eventually_lt_const hp.2)
  have hc := assigned_compact data σ.opposite B
  have hm : assigned σ B ⊆ U ∩ V ∩ (assigned σ.opposite B)ᶜ := by
    intro p hp
    refine ⟨⟨hb hp,?_,hl p hp⟩,Set.disjoint_left.mp (assigned_disjoint σ B) hp⟩
    obtain ⟨z,_,rfl⟩ := hp
    exact h.regular z
  obtain ⟨L,hL,hb',hs⟩ := exists_compact_between (assigned_compact data σ B)
    ((hu.inter ho).inter hc.isClosed.isOpen_compl) hm
  have hd (p : M) (hp : p ∈ L \ interior L) : 0 < f p := by
    refine (h.nonneg p).lt_of_ne fun he => ?_
    have ht := h.zeros (hs hp.1).1.2.1 he.symm
    exact ((assigned_cover σ B ht).elim (fun hn => hp.2 (hb' hn)) (hs hp.1).2)
  have hf : IsCompact (L \ interior L) := hL.diff isOpen_interior
  have hw : ∃ t > (0:ℝ), ∀ z ∈ L \ interior L, t < f z := by
    rcases (L \ interior L).eq_empty_or_nonempty with hz|hz
    · exact ⟨1,one_pos,by simp [hz]⟩
    obtain ⟨z,hz',hmin⟩ := hf.exists_isMinOn hz h.smooth.continuous.continuousOn
    exact ⟨f z/2,half_pos (hd z hz'),fun _ hy => (half_lt_self (hd z hz')).trans_le (hmin hy)⟩
  obtain ⟨t,ht,ht'⟩ := hw
  exact ⟨L,t,ht,hL,fun _ hp => (hs hp).1.1,hb',fun _ hp => (hs hp).1.2,
    fun p hp hq => Classical.byContradiction fun hn => hq.not_gt (ht' p ⟨hp,hn⟩)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
