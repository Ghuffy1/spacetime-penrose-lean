module

public import JSPPenrose.CompactC1Jet
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A Banach model for C1 functions whose derivative has a fixed Holder exponent. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace JSPPenrose.HolderDerivativeJet

noncomputable section

open scoped NNReal

open Filter Metric Set
open scoped Topology BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} [CompactSpace K]

instance instBaseNormedSpace (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K) :
    NormedSpace ℝ (CompactC1Jet.Space hconvex hclosure) :=
  ClosedSubmodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := CompactC1Jet.Ambient K)
    (CompactC1Jet.closedSubmodule hconvex hclosure)

abbrev DistinctPairs (K : Set E) := {pair : K × K // pair.1 ≠ pair.2}

abbrev Ambient (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K) :=
  CompactC1Jet.Space hconvex hclosure × (DistinctPairs K →ᵇ (E →L[ℝ] ℝ))

def compatible (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) (jet : Ambient hconvex hclosure) : Prop :=
  ∀ pair : DistinctPairs K,
    dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ) • jet.2 pair =
      ((jet.1 : CompactC1Jet.Ambient K) pair.val.1).2 -
        ((jet.1 : CompactC1Jet.Ambient K) pair.val.2).2

def submodule (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) : Submodule ℝ (Ambient hconvex hclosure) where
  carrier := {jet | compatible hconvex hclosure exponent jet}
  zero_mem' := by
    intro pair
    simp
  add_mem' := by
    intro first second hfirst hsecond pair
    change _ • (first.2 pair + second.2 pair) =
      (((first.1 : CompactC1Jet.Ambient K) pair.val.1).2 +
        ((second.1 : CompactC1Jet.Ambient K) pair.val.1).2) -
      (((first.1 : CompactC1Jet.Ambient K) pair.val.2).2 +
        ((second.1 : CompactC1Jet.Ambient K) pair.val.2).2)
    rw [smul_add, hfirst pair, hsecond pair]
    abel
  smul_mem' := by
    intro scalar jet hjet pair
    change _ • (scalar • jet.2 pair) =
      scalar • ((jet.1 : CompactC1Jet.Ambient K) pair.val.1).2 -
        scalar • ((jet.1 : CompactC1Jet.Ambient K) pair.val.2).2
    rw [smul_comm, hjet pair, smul_sub]

def closedSubmodule (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) : ClosedSubmodule ℝ (Ambient hconvex hclosure) where
  toSubmodule := submodule hconvex hclosure exponent
  isClosed' := by
    change IsClosed {jet : Ambient hconvex hclosure |
      ∀ pair : DistinctPairs K,
        dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ) • jet.2 pair =
          ((jet.1 : CompactC1Jet.Ambient K) pair.val.1).2 -
            ((jet.1 : CompactC1Jet.Ambient K) pair.val.2).2}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro pair
    exact isClosed_eq (by fun_prop) (by fun_prop)

abbrev Space (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) : Type _ :=
  ↥(closedSubmodule hconvex hclosure exponent)

instance instNormedAddCommGroupSpace (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) : NormedAddCommGroup (Space hconvex hclosure exponent) := by
  let B := closedSubmodule hconvex hclosure exponent
  let H : AddSubgroup (Ambient hconvex hclosure) := {
    carrier := (B : Set (Ambient hconvex hclosure))
    zero_mem' := B.zero_mem
    add_mem' := fun hx hy => B.add_mem hx hy
    neg_mem' := by
      intro v hv pair
      change _ • (-(v.2 pair)) = -(((v.1 : CompactC1Jet.Ambient K) pair.val.1).2) - -(((v.1 : CompactC1Jet.Ambient K) pair.val.2).2)
      rw [smul_neg, hv pair]
      abel }
  exact @AddSubgroup.normedAddCommGroup (Ambient hconvex hclosure) _ H

instance (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) : CompleteSpace (Space hconvex hclosure exponent) := by
  change CompleteSpace ↥(closedSubmodule hconvex hclosure exponent)
  infer_instance

theorem norm_le_iff (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) (jet : Space hconvex hclosure exponent)
    (bound : ℝ) (hbound : 0 ≤ bound) :
    ‖jet‖ ≤ bound ↔
      ‖jet.val.1‖ ≤ bound ∧
        ∀ first last : K,
          ‖((jet.val.1 : CompactC1Jet.Ambient K) first).2 -
            ((jet.val.1 : CompactC1Jet.Ambient K) last).2‖ ≤
              bound * dist (first : E) (last : E) ^ (exponent : ℝ) := by
  change ‖jet.val‖ ≤ bound ↔ _
  rw [norm_prod_le_iff]
  constructor
  · rintro ⟨hfirst, hquotient⟩
    refine ⟨hfirst, ?_⟩
    intro first last
    by_cases hequal : first = last
    · subst last
      simp only [sub_self, norm_zero]
      exact mul_nonneg hbound (Real.rpow_nonneg dist_nonneg _)
    · let pair : DistinctPairs K := ⟨(first, last), hequal⟩
      have hrelation := jet.property pair
      have hpoint := (jet.val.2.norm_coe_le_norm pair).trans hquotient
      rw [← hrelation, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hpoint (Real.rpow_nonneg dist_nonneg _)).trans_eq
        (mul_comm _ bound)
  · rintro ⟨hfirst, hholder⟩
    refine ⟨hfirst, (BoundedContinuousFunction.norm_le hbound).mpr ?_⟩
    intro pair
    have hne : (pair.val.1 : E) ≠ (pair.val.2 : E) :=
      fun hequal => pair.property (Subtype.ext hequal)
    have hpower : 0 < dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ) :=
      Real.rpow_pos_of_pos (dist_pos.mpr hne) _
    have hrelation := jet.property pair
    have h := hholder pair.val.1 pair.val.2
    rw [← hrelation, norm_smul, Real.norm_eq_abs, abs_of_pos hpower] at h
    exact (mul_le_mul_iff_right₀ hpower).mp (h.trans_eq (mul_comm bound _))

def ofJet (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) (jet : CompactC1Jet.Space hconvex hclosure)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hholder : ∀ first last : K,
      ‖((jet : CompactC1Jet.Ambient K) first).2 -
        ((jet : CompactC1Jet.Ambient K) last).2‖ ≤
          constant * dist (first : E) (last : E) ^ (exponent : ℝ)) :
    Space hconvex hclosure exponent := by
  have _ := hconstant
  let power := fun pair : DistinctPairs K =>
    dist (pair.val.1 : E) (pair.val.2 : E) ^ (exponent : ℝ)
  have hpositive (pair : DistinctPairs K) : 0 < power pair := by
    apply Real.rpow_pos_of_pos
    apply dist_pos.mpr
    exact fun hequal => pair.property (Subtype.ext hequal)
  have hpower : Continuous power :=
    (Real.continuous_rpow_const exponent.coe_nonneg).comp (by fun_prop)
  let quotient := fun pair : DistinctPairs K =>
    (power pair)⁻¹ • (((jet : CompactC1Jet.Ambient K) pair.val.1).2 -
      ((jet : CompactC1Jet.Ambient K) pair.val.2).2)
  have hquotient : Continuous quotient :=
    (hpower.inv₀ (fun pair => (hpositive pair).ne')).smul (by fun_prop)
  have hquotientBound (pair : DistinctPairs K) : ‖quotient pair‖ ≤ constant := by
    dsimp only [quotient]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpositive pair))]
    calc
      _ ≤ (power pair)⁻¹ * (constant * power pair) :=
        mul_le_mul_of_nonneg_left (hholder pair.val.1 pair.val.2)
          (inv_nonneg.mpr (hpositive pair).le)
      _ = constant := by field_simp [(hpositive pair).ne']
  let bounded := BoundedContinuousFunction.ofNormedAddCommGroup
    quotient hquotient constant hquotientBound
  refine ⟨(jet, bounded), ?_⟩
  intro pair
  change power pair • ((power pair)⁻¹ • (((jet : CompactC1Jet.Ambient K) pair.val.1).2 - ((jet : CompactC1Jet.Ambient K) pair.val.2).2)) = _
  rw [smul_smul, mul_inv_cancel₀ (hpositive pair).ne', one_smul]

theorem ofJet_first (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) (jet : CompactC1Jet.Space hconvex hclosure)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hholder : ∀ first last : K,
      ‖((jet : CompactC1Jet.Ambient K) first).2 -
        ((jet : CompactC1Jet.Ambient K) last).2‖ ≤
          constant * dist (first : E) (last : E) ^ (exponent : ℝ)) :
    (ofJet hconvex hclosure exponent jet constant hconstant hholder).val.1 = jet := rfl

theorem ofJet_norm_le (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) (jet : CompactC1Jet.Space hconvex hclosure)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hholder : ∀ first last : K,
      ‖((jet : CompactC1Jet.Ambient K) first).2 -
        ((jet : CompactC1Jet.Ambient K) last).2‖ ≤
          constant * dist (first : E) (last : E) ^ (exponent : ℝ)) :
    ‖ofJet hconvex hclosure exponent jet constant hconstant hholder‖ ≤ max ‖jet‖ constant := by
  apply (norm_le_iff hconvex hclosure exponent _ (max ‖jet‖ constant)
    ((norm_nonneg jet).trans (le_max_left _ _))).mpr
  refine ⟨le_max_left _ _, ?_⟩
  intro first last
  exact (hholder first last).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

theorem scalar_contDiffOn_one
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (exponent : ℝ≥0) (jet : Space hconvex hclosure exponent)
    (hunique : UniqueDiffOn ℝ K) :
    ContDiffOn ℝ 1 (CompactC1Jet.scalar (jet.val.1 : CompactC1Jet.Ambient K)) K :=
  CompactC1Jet.scalar_contDiffOn_one jet.val.1.property hunique

end

end JSPPenrose.HolderDerivativeJet
