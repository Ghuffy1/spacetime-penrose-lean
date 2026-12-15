module

public import JSPPenrose.HolderDerivativeJet
public import Mathlib.Analysis.Normed.Group.Constructions

/-! Matching finite local C1 Holder jets with an exact zero outer trace. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteHolderJetSpace

noncomputable section

open scoped NNReal

open Set
open scoped Topology

variable {Index E X : Type*} [Fintype Index]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (patch : Index → Set E) [∀ index, CompactSpace (patch index)]
  (hconvex : ∀ index, Convex ℝ (patch index))
  (hclosure : ∀ index, closure (interior (patch index)) = patch index)
  (exponent : ℝ≥0)

local instance holderGroup (index : Index) : NormedAddCommGroup
    (HolderDerivativeJet.Space (hconvex index) (hclosure index) exponent) :=
  HolderDerivativeJet.instNormedAddCommGroupSpace _ _ _

local instance holderNormed (index : Index) : NormedSpace ℝ
    (HolderDerivativeJet.Space (hconvex index) (hclosure index) exponent) :=
  ClosedSubmodule.normedSpace (𝕜 := ℝ) (R := ℝ)
    (E := HolderDerivativeJet.Ambient (hconvex index) (hclosure index))
    (HolderDerivativeJet.closedSubmodule (hconvex index) (hclosure index) exponent)

abbrev Ambient :=
  (index : Index) → HolderDerivativeJet.Space (hconvex index) (hclosure index) exponent

local instance ambientMonoid : AddCommMonoid (Ambient patch hconvex hclosure exponent) :=
  @Pi.addCommMonoid Index _ (fun index => (holderGroup patch hconvex hclosure exponent index).toAddCommMonoid)

local instance ambientModule : Module ℝ (Ambient patch hconvex hclosure exponent) :=
  @Pi.module Index _ ℝ _ _ (fun index => (holderNormed patch hconvex hclosure exponent index).toModule)

def value (family : Ambient patch hconvex hclosure exponent)
    (index : Index) (point : patch index) : ℝ :=
  (((family index).val.1 : CompactC1Jet.Ambient (patch index)) point).1

def submodule (back : Index → E → X) (outer : Set X) :
    Submodule ℝ (Ambient patch hconvex hclosure exponent) where
  carrier := {family |
    (∀ first last (left : patch first) (right : patch last),
      back first left = back last right →
        value patch hconvex hclosure exponent family first left =
          value patch hconvex hclosure exponent family last right) ∧
    (∀ index (point : patch index), back index point ∈ outer →
      value patch hconvex hclosure exponent family index point = 0)}
  zero_mem' := by
    constructor
    · intro first last left right hagree
      rfl
    · intro index point houter
      rfl
  add_mem' := by
    rintro first last ⟨hfirst, hfirstZero⟩ ⟨hlast, hlastZero⟩
    constructor
    · intro leftIndex rightIndex left right hagree
      change value patch hconvex hclosure exponent first leftIndex left +
          value patch hconvex hclosure exponent last leftIndex left =
        value patch hconvex hclosure exponent first rightIndex right +
          value patch hconvex hclosure exponent last rightIndex right
      rw [hfirst leftIndex rightIndex left right hagree,
        hlast leftIndex rightIndex left right hagree]
    · intro index point houter
      change value patch hconvex hclosure exponent first index point +
        value patch hconvex hclosure exponent last index point = 0
      rw [hfirstZero index point houter, hlastZero index point houter, add_zero]
  smul_mem' := by
    rintro scalar family ⟨hfamily, hzero⟩
    constructor
    · intro first last left right hagree
      change scalar * value patch hconvex hclosure exponent family first left =
        scalar * value patch hconvex hclosure exponent family last right
      rw [hfamily first last left right hagree]
    · intro index point houter
      change scalar * value patch hconvex hclosure exponent family index point = 0
      rw [hzero index point houter, mul_zero]

def closedSubmodule (back : Index → E → X) (outer : Set X) :
    ClosedSubmodule ℝ (Ambient patch hconvex hclosure exponent) where
  toSubmodule := submodule patch hconvex hclosure exponent back outer
  isClosed' := by
    change IsClosed {family : Ambient patch hconvex hclosure exponent |
      (∀ first last (left : patch first) (right : patch last),
        back first left = back last right →
          value patch hconvex hclosure exponent family first left =
            value patch hconvex hclosure exponent family last right) ∧
      (∀ index (point : patch index), back index point ∈ outer →
        value patch hconvex hclosure exponent family index point = 0)}
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [ofPred_forall]
      refine isClosed_iInter fun first => isClosed_iInter fun last =>
        isClosed_iInter fun left => isClosed_iInter fun right => isClosed_iInter fun hagree => ?_
      exact isClosed_eq (by unfold value; fun_prop) (by unfold value; fun_prop)
    · simp only [ofPred_forall]
      refine isClosed_iInter fun index => isClosed_iInter fun point => isClosed_iInter fun houter => ?_
      exact isClosed_eq (by unfold value; fun_prop) continuous_const

abbrev Space (back : Index → E → X) (outer : Set X) :=
  ↥(closedSubmodule patch hconvex hclosure exponent back outer)

instance (back : Index → E → X) (outer : Set X) :
    CompleteSpace (Space patch hconvex hclosure exponent back outer) := by
  change CompleteSpace ↥(closedSubmodule patch hconvex hclosure exponent back outer)
  infer_instance

theorem norm_le_iff (back : Index → E → X) (outer : Set X)
    (family : Space patch hconvex hclosure exponent back outer)
    (bound : ℝ) (hbound : 0 ≤ bound) :
    ‖family‖ ≤ bound ↔ ∀ index, ‖family.val index‖ ≤ bound := by
  change ‖family.val‖ ≤ bound ↔ _
  exact pi_norm_le_iff_of_nonneg hbound

def covered (back : Index → E → X) : Set X :=
  {point | ∃ index, ∃ localPoint : patch index, back index localPoint = point}

def reconstruct (back : Index → E → X) (outer : Set X)
    (family : Space patch hconvex hclosure exponent back outer) (point : X) : ℝ := by
  classical
  exact if hpoint : point ∈ covered patch back then
    value patch hconvex hclosure exponent family.val hpoint.choose hpoint.choose_spec.choose
  else 0

theorem reconstruct_local (back : Index → E → X) (outer : Set X)
    (family : Space patch hconvex hclosure exponent back outer)
    (index : Index) (point : patch index) :
    reconstruct patch hconvex hclosure exponent back outer family (back index point) =
      value patch hconvex hclosure exponent family.val index point := by
  classical
  have hpoint : back index point ∈ covered patch back := ⟨index, point, rfl⟩
  simp only [reconstruct, dif_pos hpoint]
  exact family.property.1 hpoint.choose index hpoint.choose_spec.choose point
    hpoint.choose_spec.choose_spec

theorem reconstruct_zero_on_outer (back : Index → E → X) (outer : Set X)
    (family : Space patch hconvex hclosure exponent back outer) :
    ∀ point ∈ outer, reconstruct patch hconvex hclosure exponent back outer family point = 0 := by
  classical
  intro point houter
  by_cases hpoint : point ∈ covered patch back
  · simp only [reconstruct, dif_pos hpoint]
    exact family.property.2 hpoint.choose hpoint.choose_spec.choose
      (hpoint.choose_spec.choose_spec.symm ▸ houter)
  · simp only [reconstruct, dif_neg hpoint]

theorem reconstruct_local_contDiffOn (back : Index → E → X) (outer : Set X)
    (family : Space patch hconvex hclosure exponent back outer)
    (hunique : ∀ index, UniqueDiffOn ℝ (patch index)) (index : Index) :
    ContDiffOn ℝ 1
      (reconstruct patch hconvex hclosure exponent back outer family ∘ back index) (patch index) := by
  apply (HolderDerivativeJet.scalar_contDiffOn_one (hconvex index) (hclosure index)
    exponent (family.val index) (hunique index)).congr
  intro point hpoint
  exact (reconstruct_local patch hconvex hclosure exponent back outer family
    index ⟨point, hpoint⟩).trans (CompactC1Jet.scalar_of_mem _ hpoint).symm

def ofLocalJets (back : Index → E → X) (outer : Set X) (function : X → ℝ)
    (family : Ambient patch hconvex hclosure exponent)
    (hfamily : ∀ index (point : patch index),
      value patch hconvex hclosure exponent family index point = function (back index point))
    (houter : ∀ point ∈ outer, function point = 0) :
    Space patch hconvex hclosure exponent back outer := by
  refine ⟨family, ?_, ?_⟩
  · intro first last left right hagree
    rw [hfamily first left, hfamily last right, hagree]
  · intro index point hpoint
    rw [hfamily index point, houter _ hpoint]

theorem reconstruct_ofLocalJets (back : Index → E → X) (outer : Set X) (function : X → ℝ)
    (family : Ambient patch hconvex hclosure exponent)
    (hfamily : ∀ index (point : patch index),
      value patch hconvex hclosure exponent family index point = function (back index point))
    (houter : ∀ point ∈ outer, function point = 0) :
    EqOn (reconstruct patch hconvex hclosure exponent back outer
      (ofLocalJets patch hconvex hclosure exponent back outer function family hfamily houter))
      function (covered patch back) := by
  rintro point ⟨index, localPoint, rfl⟩
  rw [reconstruct_local]
  exact hfamily index localPoint

def ofFunction (back : Index → E → X) (outer : Set X) (function : X → ℝ)
    (hfunction : ∀ index, ContDiffOn ℝ 1 (function ∘ back index) (patch index))
    (hunique : ∀ index, UniqueDiffOn ℝ (patch index))
    (constant : Index → ℝ) (hconstant : ∀ index, 0 ≤ constant index)
    (hholder : ∀ index, ∀ first ∈ patch index, ∀ last ∈ patch index,
      ‖fderivWithin ℝ (function ∘ back index) (patch index) first -
        fderivWithin ℝ (function ∘ back index) (patch index) last‖ ≤
          constant index * dist first last ^ (exponent : ℝ))
    (houter : ∀ point ∈ outer, function point = 0) :
    Space patch hconvex hclosure exponent back outer := by
  let family : Ambient patch hconvex hclosure exponent := fun index =>
    HolderDerivativeJet.ofJet (hconvex index) (hclosure index) exponent
      (CompactC1Jet.ofFunctionToSpace (hconvex index) (hclosure index)
        (function ∘ back index) (hfunction index) (hunique index))
      (constant index) (hconstant index)
      (fun first last => hholder index first first.property last last.property)
  exact ofLocalJets patch hconvex hclosure exponent back outer function family
    (fun index point => rfl) houter

theorem reconstruct_ofFunction (back : Index → E → X) (outer : Set X) (function : X → ℝ)
    (hfunction : ∀ index, ContDiffOn ℝ 1 (function ∘ back index) (patch index))
    (hunique : ∀ index, UniqueDiffOn ℝ (patch index))
    (constant : Index → ℝ) (hconstant : ∀ index, 0 ≤ constant index)
    (hholder : ∀ index, ∀ first ∈ patch index, ∀ last ∈ patch index,
      ‖fderivWithin ℝ (function ∘ back index) (patch index) first -
        fderivWithin ℝ (function ∘ back index) (patch index) last‖ ≤
          constant index * dist first last ^ (exponent : ℝ))
    (houter : ∀ point ∈ outer, function point = 0) :
    EqOn (reconstruct patch hconvex hclosure exponent back outer
      (ofFunction patch hconvex hclosure exponent back outer function hfunction hunique
        constant hconstant hholder houter)) function (covered patch back) := by
  rintro point ⟨index, localPoint, rfl⟩
  rw [reconstruct_local]
  rfl

private theorem holderJet_eq_of_first_eq {K : Set E} [CompactSpace K]
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0)
    (first last : HolderDerivativeJet.Space hconvex hclosure exponent)
    (hfirst : first.val.1 = last.val.1) : first = last := by
  apply Subtype.ext
  apply Prod.ext hfirst
  apply BoundedContinuousFunction.ext
  intro pair
  have hne : (pair.val.1 : E) ≠ (pair.val.2 : E) :=
    fun hequal => pair.property (Subtype.ext hequal)
  have hpower : dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (dist_pos.mpr hne) _).ne'
  have hscaled :
      dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ) • first.val.2 pair =
      dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ) • last.val.2 pair := by
    rw [first.property pair, last.property pair, hfirst]
  have hcancel := congrArg (fun derivative : E →L[ℝ] ℝ =>
    (dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ))⁻¹ • derivative) hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hpower, one_smul] using hcancel

theorem reconstruct_injective (back : Index → E → X) (outer : Set X)
    (hunique : ∀ index, UniqueDiffOn ℝ (patch index)) :
    Function.Injective (reconstruct patch hconvex hclosure exponent back outer) := by
  intro first last hequal
  apply Subtype.ext
  funext index
  apply holderJet_eq_of_first_eq (hconvex index) (hclosure index) exponent
  apply Subtype.ext
  apply CompactC1Jet.eq_of_scalar_eqOn (first.val index).val.1.property
    (last.val index).val.1.property (hunique index)
  intro point hpoint
  rw [CompactC1Jet.scalar_of_mem _ hpoint, CompactC1Jet.scalar_of_mem _ hpoint]
  change value patch hconvex hclosure exponent first.val index ⟨point, hpoint⟩ =
    value patch hconvex hclosure exponent last.val index ⟨point, hpoint⟩
  rw [← reconstruct_local, ← reconstruct_local, hequal]

end

end JSPPenrose.FiniteHolderJetSpace
