import JSPPenrose.FoldedSheets

/-! The double of the closure of an open set, with copy, fold and reflection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open ReflectedDouble Topology
namespace SheetDouble
variable {M : Type*} [TopologicalSpace M]
    {U : Set M} {s t : Bool} {p q : M}

def seam (U : Set M) : Set (closure U) := {x | x.val ∉ U}
abbrev Space (U : Set M) := ReflectedDouble.Space (seam U)
def lift (U : Set M) (s : Bool) (x : closure U) : Space U := copy (seam U) s x
def project (U : Set M) (z : Space U) : M := (fold (seam U) z).val
abbrev flip (U : Set M) := reflection (seam U)
def closedSide (U : Set M) (s : Bool) : Set (Space U) := Set.range (lift U s)
def side (U : Set M) (s : Bool) : Set (Space U) := closedSide U s ∩ project U ⁻¹' U

variable {x y : closure U} {z : Space U}

theorem repr (z : Space U) : ∃ s x, z = lift U s x := by
  refine Quotient.inductionOn z ?_
  rintro ⟨s,x⟩
  exact ⟨s,x,rfl⟩

theorem lift_eq : lift U s x = lift U t y ↔ x = y ∧ (s = t ∨ x.val ∉ U) := copy_eq_iff

theorem lift_mem : lift U s x ∈ closedSide U t ↔ s = t ∨ x.val ∉ U := by
  constructor
  · rintro ⟨y,hy⟩
    exact (lift_eq.mp hy.symm).2
  exact fun h => ⟨x,(lift_eq.mpr ⟨rfl,h⟩).symm⟩

theorem side_mem : lift U s x ∈ side U t ↔ s = t ∧ x.val ∈ U := by
  change (lift U s x ∈ closedSide U t ∧ x.val ∈ U) ↔ _
  rw [lift_mem]
  tauto

theorem lift_continuous (U : Set M) (s : Bool) : Continuous (lift U s) := continuous_copy _ _
theorem project_continuous (U : Set M) : Continuous (project U) :=
  continuous_subtype_val.comp (continuous_fold _)
theorem project_mem (z : Space U) : project U z ∈ closure U := (fold (seam U) z).property

theorem flip_lift (s : Bool) (x : closure U) : flip U (lift U s x) = lift U (!s) x := rfl
theorem flip_twice (z : Space U) : flip U (flip U z) = z := swap_twice _ _
theorem flip_fixed (z : Space U) : flip U z = z ↔ project U z ∉ U := reflection_fixed_iff _ _
theorem flip_project (z : Space U) : project U (flip U z) = project U z := by
  obtain ⟨s,x,rfl⟩ := repr z
  rfl

theorem closed_seam (h : IsOpen U) : IsClosed (seam U) := h.isClosed_compl.preimage continuous_subtype_val
theorem t2 [T2Space M] (h : IsOpen U) : T2Space (Space U) := hausdorff (closed_seam h)

theorem side_open (h : IsOpen U) (s : Bool) : IsOpen (side U s) := by
  have he : side U s = copy (seam U) s '' ((Subtype.val : closure U → M) ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,hx,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact side_mem.mpr ⟨rfl,hx⟩
  rw [he]
  exact open_copy_image s (h.preimage continuous_subtype_val)
    (Set.disjoint_left.mpr fun _ hx hn => hn hx)

theorem closedSide_compl (U : Set M) (s : Bool) : (closedSide U s)ᶜ = side U (!s) := by
  ext z
  obtain ⟨t,x,rfl⟩ := repr z
  rw [mem_compl_iff,lift_mem,side_mem]
  cases t <;> cases s <;> simp

theorem side_closed (h : IsOpen U) (s : Bool) : IsClosed (closedSide U s) :=
  isOpen_compl_iff.mp (by rw [closedSide_compl]; exact side_open h _)

theorem closed_embedding (h : IsOpen U) (s : Bool) : IsClosedEmbedding (lift U s) :=
  ⟨copy_isEmbedding _ _,side_closed h s⟩

theorem side_closed_union (U : Set M) (s : Bool) : closedSide U s ∪ closedSide U (!s) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨t,x,rfl⟩ := repr z
  rw [mem_union,lift_mem,lift_mem]
  cases s <;> cases t <;> simp

end SheetDouble

end JSPPenrose.FixedProfileJet.ExhaustionData
