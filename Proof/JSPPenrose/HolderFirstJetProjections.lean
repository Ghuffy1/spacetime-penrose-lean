module

public import JSPPenrose.HolderDerivativeJet


/-! Exponent lowering and compactness for compatible Holder first jets. -/

@[expose] public section

namespace JSPPenrose.HolderDerivativeJet

noncomputable section

open scoped NNReal

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} [CompactSpace K]

theorem eq_of_first_eq (hconvex : Convex ℝ K)
    (hclosure : closure (interior K) = K) (exponent : ℝ≥0)
    (first last : Space hconvex hclosure exponent)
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

theorem first_norm_le (hconvex : Convex ℝ K)
    (hclosure : closure (interior K) = K) (exponent : ℝ≥0)
    (jet : Space hconvex hclosure exponent) : ‖jet.val.1‖ ≤ ‖jet‖ :=
  ((norm_le_iff hconvex hclosure exponent jet ‖jet‖ (norm_nonneg jet)).mp le_rfl).1


end

end JSPPenrose.HolderDerivativeJet
