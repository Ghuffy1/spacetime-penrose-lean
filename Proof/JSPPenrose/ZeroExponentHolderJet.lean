module

public import JSPPenrose.HolderFirstJetProjections

/-! The zero-exponent jet norm is equivalent to the ordinary compatible C1 jet norm. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HolderDerivativeJet

noncomputable section

open Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} [CompactSpace K]

private theorem c1_derivative_norm_le
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (jet : CompactC1Jet.Space hconvex hclosure) (point : K) :
    ‖((jet : CompactC1Jet.Ambient K) point).2‖ ≤ ‖jet‖ := by
  have hnorm : ‖(jet : CompactC1Jet.Ambient K)‖ = ‖jet‖ := rfl
  exact (norm_snd_le ((jet : CompactC1Jet.Ambient K) point)).trans
    ((ContinuousMap.norm_coe_le_norm (jet : CompactC1Jet.Ambient K) point).trans_eq hnorm)

def ofC1Jet (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (jet : CompactC1Jet.Space hconvex hclosure) : Space hconvex hclosure 0 :=
  ofJet hconvex hclosure 0 jet (2 * ‖jet‖) (by positivity) (by
    intro first last
    simp only [NNReal.coe_zero, Real.rpow_zero, mul_one]
    exact (norm_sub_le _ _).trans
      ((add_le_add (c1_derivative_norm_le hconvex hclosure jet first)
        (c1_derivative_norm_le hconvex hclosure jet last)).trans_eq (two_mul ‖jet‖).symm))

theorem ofC1Jet_first (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (jet : CompactC1Jet.Space hconvex hclosure) :
    (ofC1Jet hconvex hclosure jet).val.1 = jet := rfl

theorem ofC1Jet_norm_le (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (jet : CompactC1Jet.Space hconvex hclosure) :
    ‖ofC1Jet hconvex hclosure jet‖ ≤ 2 * ‖jet‖ := by
  apply (ofJet_norm_le hconvex hclosure 0 jet (2 * ‖jet‖) (by positivity) _).trans
  exact max_le (by nlinarith [norm_nonneg jet]) le_rfl

theorem zero_exponent_norm_le_two_first
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (jet : Space hconvex hclosure 0) :
    ‖jet‖ ≤ 2 * ‖jet.val.1‖ := by
  have hequal : jet = ofC1Jet hconvex hclosure jet.val.1 :=
    eq_of_first_eq hconvex hclosure 0 _ _ rfl
  exact (congrArg norm hequal).trans_le (ofC1Jet_norm_le hconvex hclosure jet.val.1)

theorem zero_exponent_norm_comparison
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (jet : Space hconvex hclosure 0) :
    ‖jet.val.1‖ ≤ ‖jet‖ ∧ ‖jet‖ ≤ 2 * ‖jet.val.1‖ :=
  ⟨first_norm_le hconvex hclosure 0 jet,
    zero_exponent_norm_le_two_first hconvex hclosure jet⟩

end

end JSPPenrose.HolderDerivativeJet
