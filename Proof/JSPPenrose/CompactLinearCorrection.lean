import JSPPenrose.AssembledStress

/-! The two symmetric, compactly supported corrections with uniform derivative estimates and explicit moment residuals. -/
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

variable {K : Set E} {F : T → Source} {g : Source}

variable {V : T → I → Source}

variable {Ω : Set E}

structure Correction (Ω : Set E) (B : T → ℝ) (n : ℕ) (A : T → Field) : Prop where
  estimates : JetField B n A
  symmetric : ∀ r, Symmetric (A r)
  localized : ∃ L, IsCompact L ∧ L ⊆ Ω ∧ ∀ r, Localized (A r) L

theorem Reduces.scalar (hr : Reduces Ω B g K)
    (hs : ∀ r, tsupport (F r).fn ⊆ K) (hf : Jet B 1 (fun r => (F r).fn)) :
    ∃ A : T → Field, Correction Ω B 2 A ∧
      ∀ r x, linearScalar (A r) x = F r x - (F r).remainder g x := by
  obtain ⟨L,hc,hl,S,hj,hy,hv,he⟩ := hr F hs hf
  refine ⟨fun r => traceChange (1/2) (S r),
    ⟨hj.trace _,fun r => (hy r).trace _,L,hc,hl,fun r => (hv r).trace hc.isClosed _⟩,?_⟩
  intro r x
  rw [linearScalar,trace_cancel,he]

theorem Reduces.vector (hr : Reduces Ω B g K) (hg : tsupport g.fn ⊆ Ω)
    (hk : IsCompact K) (hs : ∀ r i, tsupport (V r i).fn ⊆ K)
    (hf : ∀ i, Jet B 1 (fun r => (V r i).fn)) :
    ∃ A : T → Field, Correction Ω B 1 A ∧
      ∀ r i x, linearMomentum (A r) i x = V r i x - vectorResidual (V r) g i x := by
  have hv (i : I) := hr (fun r => V r i) (fun r => hs r i) (hf i)
  unfold Solvable at hv
  choose L hL hl S hj hy hloc he using hv
  let H := fun r i => S i r
  let A := fun r => assembled (V r) g (H r)
  have hj' : JetField B 1 A := by
    intro i j
    exact (lift_jet (A := H) (n := 1) hj i j).sub
      (size_mul (centered_size hk hs (fun k => (hf k).bound) i j) g.smooth g.compact 1)
  have hsymm (r : T) : Symmetric (A r) :=
    assembled_symmetric (V r) g (A := H r) (fun i => hy i r)
  let U := tsupport g.fn ∪ ⋃ i, L i
  have hu : IsCompact U := IsCompact.union g.compact (isCompact_iUnion hL)
  have hsub : U ⊆ Ω := union_subset hg (iUnion_subset hl)
  have ha (r : T) : Localized (A r) U := by
    refine assembled_local (V r) g (A := H r) hu.isClosed ?_ subset_union_left
    exact fun k i j => (hloc k r i j).trans ((subset_iUnion L k).trans subset_union_right)
  refine ⟨fun r => traceChange (1/2) (A r),
    ⟨hj'.trace _,fun r => (hsymm r).trace _,U,hu,hsub,fun r => (ha r).trace hu.isClosed _⟩,?_⟩
  exact fun r => assembled_div (V r) g (A := H r)
    (fun i => (hj i).regular r) (fun i => he i r)

end JSPPenrose.RestCorrection
