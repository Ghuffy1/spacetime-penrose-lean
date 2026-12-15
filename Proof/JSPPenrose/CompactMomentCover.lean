import JSPPenrose.CorrectionSplit

/-! Finite localization of a family of sources with one prescribed common moment carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {Ω K L : Set E} {g : Source}

theorem Reduces.mono (h : Reduces Ω B g K) (e : L ⊆ K) : Reduces Ω B g L :=
  fun F hs => h F fun r => (hs r).trans e

theorem reduces_empty : Reduces Ω B g ∅ := by
  intro F hs _
  have hz (r : T) : (F r).fn = fun _ => 0 := by
    funext x
    by_contra hn
    exact hs r (subset_tsupport _ hn)
  apply Solvable.zero.congr
  intro r x
  have hm : (F r).total = 0 := by simp [Source.total,hz]
  have hv (i : I) : (F r).moment i = 0 := by simp [Source.moment,hz]
  rw [(F r).remainder_zero g hm hv,hz,sub_zero]

theorem Reduces.split {a : Source} {U : Set E} (hc : IsClosed K)
    (ho : IsOpen U) (ha : ∀ x ∈ U, a x = 1)
    (h₁ : Reduces Ω B g (tsupport a.fn)) (h₂ : Reduces Ω B g (K \ U)) :
    Reduces Ω B g K := by
  intro F hs hf
  have hm := hf.mul_test a.smooth a.compact
  have h₃ := h₁ (fun r => a.piece (F r)) (fun r => Source.piece_support _ _) hm
  have h₄ := h₂ (fun r => a.rest (F r))
    (fun r => Source.rest_support hc (hs r) ho ha) (hf.sub hm)
  apply (h₃.add h₄).congr
  intro r x
  rw [Source.split_remainder g (Source.split_identity a (F r))]
  linear_combination -(Source.split_identity a (F r) x)

abbrev PatchCover (Ω : Set E) (B : T → ℝ) (g : Source) :=
  {U : Set E // IsOpen U ∧ ∃ a : Source, (∀ x ∈ U, a x = 1) ∧ Reduces Ω B g (tsupport a.fn)}

theorem reduces_finite {s : Finset (PatchCover Ω B g)} (hc : IsClosed K)
    (h : K ⊆ ⋃ U ∈ s, U.val) : Reduces Ω B g K := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    apply reduces_empty.mono
    simpa using h
  | @insert U s _ ih =>
    obtain ⟨ho,a,ha,hu⟩ := U.property
    apply Reduces.split hc ho ha hu
    apply ih (hc.sdiff ho)
    intro x hx
    have he := h hx.1
    simp only [mem_iUnion,Finset.mem_insert] at he ⊢
    obtain ⟨V,hV,hxV⟩ := he
    rcases hV with rfl | hV
    · exact (hx.2 hxV).elim
    · exact ⟨V,hV,hxV⟩

theorem reached_compact (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {p : E} (hp : p ∈ Ω) (h : Reached Ω B g p)
    (hk : IsCompact K) (hs : K ⊆ Ω) : Reduces Ω B g K := by
  have hcov : K ⊆ ⋃ U : PatchCover Ω B g, U.val := by
    intro x hx
    obtain ⟨L,hl,hi⟩ := patch_around ho (hs hx)
    obtain ⟨a,ha,U,hu,hxU,hv⟩ := cutoff_around hi
    have hd := (reached_all ho hc hp h (hs hx) L hl hi).mono ha
    exact mem_iUnion.mpr ⟨⟨U,hu,a,hv,hd⟩,hxU⟩
  obtain ⟨s,hs'⟩ := hk.elim_finite_subcover
    (fun U : PatchCover Ω B g => U.val) (fun U => U.property.1) hcov
  exact reduces_finite hk.isClosed hs'

theorem compact_reduction (ho : IsOpen Ω) (hc : IsConnected Ω) (B : T → ℝ) :
    ∃ g : Source, g.total = 1 ∧ tsupport g.fn ⊆ Ω ∧
      ∀ K, IsCompact K → K ⊆ Ω → Reduces Ω B g K := by
  obtain ⟨p,hp⟩ := hc.nonempty
  obtain ⟨L,hl,hi⟩ := patch_around ho hp
  obtain ⟨g,hg,ht⟩ := bump_around hi
  exact ⟨g,ht,hg.trans hl.inside,fun _ =>
    reached_compact ho hc.isPreconnected hp ((hl.reduces hg ht).reached hi)⟩

end JSPPenrose.RestCorrection
