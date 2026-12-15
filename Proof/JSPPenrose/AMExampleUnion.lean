import JSPPenrose.AMExampleTorusAtlas
import JSPPenrose.AMExampleLocal
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The disjoint sum and its proper Euclidean position function. The whole torus maps to one fixed point of the unit sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Joined

abbrev X := Solid.Exterior ⊕ Torus.Space

def C : Set X := range Sum.inl

lemma exterior_mem (p : Solid.Exterior) : Sum.inl p ∈ C := ⟨_,rfl⟩

lemma compact_extra : IsCompact (Cᶜ) := by
  unfold C
  rw [compl_range_inl]
  exact isCompact_range continuous_inr

lemma bd : (I₃).boundary X = Sum.inl '' (I₃).boundary Solid.Exterior := by
  have he : (I₃).boundary Torus.Space = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p
    have hi := chart_interior
      (X:=Torus.Space) ⟨Torus.lift p,Torus.lift_smooth p,Torus.reverse_smooth p⟩
      (Torus.center p)
    exact ((I₃).isInteriorPoint_iff_not_isBoundaryPoint p).mp hi
  rw [ModelWithCorners.boundary_disjointUnion,he,image_empty,union_empty]

lemma compact_bd : IsCompact ((I₃).boundary X) := by
  rw [bd]
  exact Solid.compact_bd.image continuous_inl

lemma exists_unit : ∃ p : Solid.Exterior, ‖Solid.pos p‖ = 1 := by
  obtain ⟨v,hv⟩ := exists_norm_eq V zero_le_one
  obtain ⟨p,hp⟩ := Solid.image_pos.symm.subset (show v ∈ {v : V | 1 ≤ ‖v‖} from hv.ge)
  exact ⟨p,by rwa [hp]⟩

def first : X → Solid.Exterior := Sum.elim id (fun _ => exists_unit.choose)
def extra : X → Torus.Space := Sum.elim (fun _ => 0) id
def pos : X → V := Solid.pos ∘ first

lemma first_smooth : ContMDiff I₃ I₃ ∞ first := contMDiff_id.sumElim contMDiff_const
lemma extra_smooth : ContMDiff I₃ I₃ ∞ extra := contMDiff_const.sumElim contMDiff_id
lemma pos_smooth : ContMDiff I₃ Iₑ ∞ pos := Solid.regular.comp first_smooth

lemma proper : IsProperMap pos := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨pos_smooth.continuous,fun {K} hK => ?_⟩
  have hsub : pos ⁻¹' K ⊆ (Sum.inl '' (Solid.pos ⁻¹' K)) ∪ Cᶜ := by
    rintro (x|x) hx
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr (by simp [C])
  exact (((Solid.closed.isProperMap.isCompact_preimage hK).image continuous_inl).union
    compact_extra).of_isClosed_subset (hK.isClosed.preimage pos_smooth.continuous) hsub

lemma bij : BijOn pos C {v | 1 ≤ ‖v‖} := by
  refine ⟨fun _ hx => ?_,?_,?_⟩
  · exact Solid.unit_le _
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ h
    exact congrArg Sum.inl (Solid.closed.injective (show Solid.pos p = Solid.pos q from h))
  · intro y hy
    obtain ⟨p,hp⟩ := Solid.image_pos.symm.subset hy
    exact ⟨Sum.inl p, exterior_mem p,hp⟩

lemma boundary : (I₃).boundary X = C ∩ {p | ‖pos p‖ = 1} := by
  rw [bd]
  ext p
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨exterior_mem p,(Solid.bd p).mp hp⟩
  · rintro ⟨⟨p,rfl⟩,hp⟩
    exact ⟨p,(Solid.bd p).mpr hp,rfl⟩

lemma other : ∃ a : V, ‖a‖ = 1 ∧ ∀ p ∉ C, pos p = a := by
  refine ⟨_,exists_unit.choose_spec,?_⟩
  rintro (p|p) hp
  · exact (hp (exterior_mem p)).elim
  · rfl

lemma injective_first (p : Solid.Exterior) :
    Function.Injective (mfderiv I₃ I₃ first (Sum.inl p)) := by
  have hi : ContMDiff I₃ I₃ ∞ (Sum.inl : Solid.Exterior → X) := ContMDiff.inl
  have hleft : Function.LeftInverse
      (mfderiv I₃ I₃ (Sum.inl : Solid.Exterior → X) p)
      (mfderiv I₃ I₃ first (Sum.inl p)) := by
    intro v
    have h : ((Sum.inl : Solid.Exterior → X) ∘ first) =ᶠ[𝓝 (Sum.inl p)] id := by
      filter_upwards [isOpen_range_inl.eventually_mem (exterior_mem p)] with z hz
      obtain ⟨z,rfl⟩ := hz
      rfl
    have he := h.mfderiv_eq (I:=I₃) (I':=I₃)
    rw [mfderiv_comp _ (hi.mdifferentiable (by simp) _) (first_smooth.mdifferentiable (by simp) _),
      mfderiv_id] at he
    exact congrArg (fun f : SpatialTangent (Sum.inl p : X) →L[ℝ] SpatialTangent (Sum.inl p : X) => f v) he
  exact hleft.injective

lemma immersion (p : Solid.Exterior) : Function.Injective (δ pos (Sum.inl p)) := by
  change Function.Injective (mfderiv I₃ Iₑ (Solid.pos ∘ first) (Sum.inl p))
  rw [mfderiv_comp _ (Solid.regular.mdifferentiable (by simp) _)
    (first_smooth.mdifferentiable (by simp) _)]
  exact (Solid.immersion p).comp (injective_first p)

end Joined

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
