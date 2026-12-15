import JSPPenrose.GlobalInitialData

/-! The topological double of a space along a closed subspace, with its folding map and reflection. -/
noncomputable section
open Set Topology Manifold
open scoped Manifold ContDiff Topology
namespace JSPPenrose.ReflectedDouble

variable {M : Type*}

/-- Two sheets of the same manifold, identified point-for-point on the seam alone. -/
def seamRelation (B : Set M) : Setoid (Bool × M) where
  r a b := a.2 = b.2 ∧ (a.1 = b.1 ∨ a.2 ∈ B)
  iseqv := {
    refl := fun _ => ⟨rfl, Or.inl rfl⟩
    symm := fun {_ _} ⟨h,k⟩ => ⟨h.symm,k.elim (fun e => Or.inl e.symm) (fun e => Or.inr (h ▸ e))⟩
    trans := fun {_ _ _} ⟨h,k⟩ ⟨l,m⟩ => ⟨h.trans l,
      k.elim (fun s => m.elim (fun t => Or.inl (s.trans t)) (fun t => Or.inr (h ▸ t))) Or.inr⟩ }

abbrev Space (B : Set M) := Quotient (seamRelation B)

def copy (B : Set M) (side : Bool) (x : M) : Space B := Quotient.mk _ (side,x)

def fold (B : Set M) : Space B → M := Quotient.lift Prod.snd (fun _ _ h => h.1)

@[simp] theorem fold_copy (B : Set M) (side : Bool) (x : M) : fold B (copy B side x) = x := rfl

theorem copy_eq_iff {B : Set M} {s t : Bool} {x y : M} :
    copy B s x = copy B t y ↔ x=y ∧ (s=t ∨ x∈B) := Quotient.eq

variable [TopologicalSpace M]

theorem continuous_copy (B : Set M) (side : Bool) : Continuous (copy B side) :=
  (continuous_quotient_mk' (s := seamRelation B)).comp (continuous_const.prodMk continuous_id)

theorem continuous_fold (B : Set M) : Continuous (fold B) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_snd

theorem copy_isEmbedding (B : Set M) (side : Bool) : IsEmbedding (copy B side) :=
  (show Function.LeftInverse (fold B) (copy B side) from fun _ => rfl).isEmbedding
    (continuous_fold B) (continuous_copy B side)

/-- Off the seam, open sets on one original sheet give open sets in the quotient itself. -/
theorem open_copy_image {B U : Set M} (s : Bool) (hu : IsOpen U) (hd : Disjoint U B) :
    IsOpen (copy B s '' U) := by
  apply isOpen_coinduced.mpr
  have he : (Quotient.mk (seamRelation B)) ⁻¹' (copy B s '' U) = ({s}:Set Bool) ×ˢ U := by
    ext ⟨t,y⟩
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨rfl,h⟩ := copy_eq_iff.mp hxy
      exact ⟨h.elim Eq.symm (fun hB => (Set.disjoint_left.mp hd hx hB).elim),hx⟩
    · rintro ⟨hs,hy⟩
      exact ⟨y,hy,by change copy B s y = copy B t y; rw [show t=s from hs]⟩
  change IsOpen ((Quotient.mk (seamRelation B)) ⁻¹' (copy B s '' U))
  rw [he]
  exact (isOpen_discrete _).prod hu

omit [TopologicalSpace M] in
theorem disjoint_sheet_images {B U : Set M} (hd : Disjoint U B) :
    Disjoint (copy B false '' U) (copy B true '' U) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain ⟨_,h⟩ := copy_eq_iff.mp he
  exact h.elim (by decide) (Set.disjoint_left.mp hd hy)

omit [TopologicalSpace M] in
/-- The preimage of a compact core is exactly its two compact sheet images. -/
theorem fold_preimage (B K : Set M) :
    fold B ⁻¹' K = (copy B false '' K) ∪ (copy B true '' K) := by
  ext z
  refine Quotient.inductionOn z ?_
  rintro ⟨s,x⟩
  constructor
  · intro hx
    cases s
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr ⟨x,hx,rfl⟩
  · rintro (⟨y,hy,e⟩|⟨y,hy,e⟩) <;> change x ∈ K <;> exact (show y=x from congrArg (fold B) e) ▸ hy

theorem compact_fold_preimage (B : Set M) {K : Set M} (hk : IsCompact K) :
    IsCompact (fold B ⁻¹' K) := by
  rw [fold_preimage]
  exact (hk.image (continuous_copy B false)).union (hk.image (continuous_copy B true))


def swapMap (B : Set M) : Space B → Space B := Quotient.lift (fun u => copy B (!u.1) u.2) (by
  intro a b h
  exact copy_eq_iff.mpr ⟨h.1,h.2.imp (congrArg Bool.not) id⟩)

theorem swap_continuous (B : Set M) : Continuous (swapMap B) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_prod_of_discrete_left.mpr
  exact fun s => continuous_copy B (!s)

omit [TopologicalSpace M] in
theorem swap_twice (B : Set M) (z : Space B) : swapMap B (swapMap B z) = z := by
  refine Quotient.inductionOn z ?_
  rintro ⟨s,x⟩
  cases s <;> rfl

/-- Reflection of the quotient, exchanging the two original copies. -/
def reflection (B : Set M) : Space B ≃ₜ Space B where
  toFun := swapMap B
  invFun := swapMap B
  left_inv := swap_twice B
  right_inv := swap_twice B
  continuous_toFun := swap_continuous B
  continuous_invFun := swap_continuous B

@[simp] theorem reflection_copy (B : Set M) (s : Bool) (x : M) :
    reflection B (copy B s x) = copy B (!s) x := rfl

theorem reflection_fixed_iff (B : Set M) (z : Space B) :
    reflection B z = z ↔ fold B z ∈ B := by
  refine Quotient.inductionOn z ?_
  rintro ⟨s,x⟩
  change copy B (!s) x = copy B s x ↔ x∈B
  rw [copy_eq_iff]
  cases s <;> simp

/-- Gluing the copies on a closed seam preserves Hausdorff separation. -/
theorem hausdorff [T2Space M] {B : Set M} (hB : IsClosed B) : T2Space (Space B) := by
  apply t2Space_iff_nhds.mpr
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  rintro ⟨s,x⟩ ⟨t,y⟩ hne
  change copy B s x ≠ copy B t y at hne
  by_cases he : x=y
  · subst y
    have hsb : s≠t := fun h => hne (copy_eq_iff.mpr ⟨rfl,Or.inl h⟩)
    have hx : x∈Bᶜ := fun h => hne (copy_eq_iff.mpr ⟨rfl,Or.inr h⟩)
    have hd : Disjoint Bᶜ B := Set.disjoint_left.mpr (fun _ h => h)
    refine ⟨copy B s '' Bᶜ,(open_copy_image s hB.isOpen_compl hd).mem_nhds ⟨x,hx,rfl⟩,
      copy B t '' Bᶜ,(open_copy_image t hB.isOpen_compl hd).mem_nhds ⟨x,hx,rfl⟩,?_⟩
    cases s <;> cases t
    · exact (hsb rfl).elim
    · exact disjoint_sheet_images hd
    · exact (disjoint_sheet_images hd).symm
    · exact (hsb rfl).elim
  · obtain ⟨U,V,hu,hv,hx,hy,hdis⟩ := t2_separation he
    exact ⟨fold B ⁻¹' U,(hu.preimage (continuous_fold B)).mem_nhds hx,
      fold B ⁻¹' V,(hv.preimage (continuous_fold B)).mem_nhds hy,hdis.preimage _⟩

/-- A nonempty seam joins two connected copies into one connected quotient. -/
theorem connected [ConnectedSpace M] {B : Set M} (hB : B.Nonempty) : ConnectedSpace (Space B) := by
  obtain ⟨x,hx⟩ := hB
  have hcov : (Set.univ : Set (Space B)) = Set.range (copy B false) ∪ Set.range (copy B true) := by
    simpa only [preimage_univ,image_univ] using fold_preimage B univ
  have hmeet : (Set.range (copy B false) ∩ Set.range (copy B true)).Nonempty :=
    ⟨copy B false x,⟨x,rfl⟩,⟨x,copy_eq_iff.mpr ⟨rfl,Or.inr hx⟩⟩⟩
  apply connectedSpace_iff_univ.mpr
  rw [hcov]
  exact (isConnected_range (continuous_copy B false)).union hmeet (isConnected_range (continuous_copy B true))

end JSPPenrose.ReflectedDouble
